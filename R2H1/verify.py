"""Replay the Lean proofs with bounded memory. Run via lake env python3 verify.py.

--reduction checks only the file submitted to Left to Solve and its two imports.
--example additionally checks the scale equivalence and the explicit half-zero example.
--resume trusts the local cache only when input and output hashes still agree.
"""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from prepare import prepare  # noqa: E402

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / "Lean"
OUT = ROOT / ".lake" / "proof-replay"
REDUCTION = "R2PriceReduction"
REDUCTION_THEOREM = "OMA.R_shuffle_square_two_cuts_R2_H1_R1.main"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def source(name):
    return SOURCES / (name.replace(".", "/") + ".lean")


def path_for(name, suffix):
    return OUT / (name.replace(".", "/") + suffix)


def digest(path):
    value = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            value.update(chunk)
    return value.hexdigest()


def dependencies(names):
    graph = {}

    def visit(name):
        if name in graph:
            return
        text = source(name).read_text(encoding="utf-8")
        deps = set(re.findall(r"^import ([\w.]+)\s*$", text, re.MULTILINE))
        deps.discard("Mathlib")
        graph[name] = deps
        for other in deps:
            visit(other)

    for name in names:
        visit(name)
    return graph


def run(cmd, env):
    p = subprocess.run(cmd, env=env, cwd=ROOT, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if p.returncode:
        raise RuntimeError(f"Lean exited with {p.returncode} for {cmd[-1]}\n{p.stdout}")
    return p.stdout


def build(options, env, graph, compiler):
    base = compiler + digest(ROOT / "lake-manifest.json") + digest(ROOT / "lean-toolchain")
    keys = {}

    def compile_one(name, key):
        obj = path_for(name, ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        record = path_for(name, ".stamp")
        if options.resume and record.is_file() and obj.is_file():
            known = record.read_text(encoding="ascii").strip()
            if known == key + " " + digest(obj):
                return "cached"
        start = time.monotonic()
        result = run(["lean", f"-j{options.threads}", "-R", str(SOURCES),
                      "-o", str(obj), str(source(name))], env)
        if result.strip():
            print(result, flush=True)
        record.write_text(key + " " + digest(obj), encoding="ascii")
        return f"{time.monotonic() - start:.1f}s"

    # Prefer long dependency chains so that independent cases can run in parallel.
    successors = {name: [] for name in graph}
    for name, deps in graph.items():
        for other in deps:
            successors[other].append(name)
    length = {}

    def remaining(name):
        if name not in length:
            length[name] = 1 + max(map(remaining, successors[name]), default=0)
        return length[name]

    todo, active = set(graph), {}
    with ThreadPoolExecutor(max_workers=options.jobs) as pool:
        while todo or active:
            ready = sorted((n for n in todo if graph[n] <= keys.keys()),
                           key=lambda n: (-remaining(n), n))
            for name in ready[:options.jobs - len(active)]:
                todo.remove(name)
                combined = base + name + digest(source(name))
                combined += "".join(keys[n] for n in sorted(graph[name]))
                key = sha256(combined.encode("utf-8")).hexdigest()
                active[pool.submit(compile_one, name, key)] = (name, key)
            if not active:
                raise RuntimeError("Import cycle in local Lean sources")
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                name, key = active.pop(future)
                status = future.result()
                keys[name] = key
                print(f"[{len(keys)}/{len(graph)}] {name}  {status}", flush=True)


def audit(options, env):
    if options.reduction or options.example:
        file = OUT / "ReductionAudit.lean"
        imports = [REDUCTION]
        theorems = [REDUCTION_THEOREM]
        if options.example:
            imports.extend(["LockExample", "Descent", "GapRepair"])
            theorems.extend("HalfZero.Descent." + name for name in
                            ("repair_iff", "repair_single", "all_scales"))
            theorems.extend("HalfZero.Descent." + name for name in
                            ("tie_of_failure", "separated", "modular", "parity",
                             "third_loss", "trailing", "trailing_modular", "single_remaining"))
            theorems.extend("HalfZero.LockExample." + name for name in
                            ("locked", "neither_site", "half_split", "repaired"))
        audit_lines = [f"import {name}" for name in imports]
        audit_lines.extend(f"#print axioms {name}" for name in theorems)
        file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
    else:
        file = ROOT / "Audit.lean"
    checks = re.findall(r"^#print axioms (\S+)", file.read_text(encoding="utf-8"),
                        re.MULTILINE)
    output = run(["lean", f"-j{options.threads}", str(file)], env)
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]"
                         r"|does not depend on any axioms)", output)
    if not checks or [n for n, _ in reports] != checks:
        raise RuntimeError("Missing or unexpected axiom report\n" + output)
    for name, items in reports:
        axioms = {s.strip() for s in items.split(",") if s.strip()}
        if not axioms <= ALLOWED:
            raise RuntimeError(f"Unexpected axiom for {name} in {axioms}")
    (OUT / "audit.txt").write_text(output, encoding="utf-8")
    print(f"Passed {len(checks)} axiom checks. Full report in {OUT / 'audit.txt'}")


def main():
    parser = ArgumentParser(description=__doc__)
    subset = parser.add_mutually_exclusive_group()
    subset.add_argument("--reduction", action="store_true")
    subset.add_argument("--example", action="store_true")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent Lean processes")
    parser.add_argument("--threads", type=int, default=3, help="Lean threads per process")
    options = parser.parse_args()
    if options.jobs < 1 or options.threads < 1:
        parser.error("--jobs and --threads must both be positive")
    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        parser.error("Use lake env python3 verify.py from the R2H1 project directory")
    compiler = run(["lean", "--version"], env).strip()
    print(compiler, flush=True)
    if "version 4.33.1," not in compiler:
        raise RuntimeError("Expected the pinned Lean 4.33.1 toolchain")
    OUT.mkdir(exist_ok=True, parents=True)
    env["LEAN_PATH"] = str(OUT) + os.pathsep + env["LEAN_PATH"]
    if options.reduction or options.example:
        names = [REDUCTION] + (["LockExample", "Descent", "GapRepair"] if options.example else [])
    else:
        prepare()
        names = [p.relative_to(SOURCES).with_suffix("").as_posix().replace("/", ".")
                 for p in SOURCES.rglob("*.lean")]
    graph = dependencies(names)
    build(options, env, graph, compiler)
    audit(options, env)


if __name__ == "__main__":
    main()
