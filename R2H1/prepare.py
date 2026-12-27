"""Restore the generated Lean modules and verify their exact hashes.

Running with --check rebuilds everything in a temporary directory.
It compares against tools/generated.sha256 and leaves the tree unchanged.
The default mode refuses to overwrite an existing file with different bytes.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
TOOLS = ROOT / "tools"
LEAN = ROOT / "Lean"
GROUPS = {"MatchedRuns": "emit_runs.py", "EighteenParts": "emit_marks.py"}


def manifest():
    entries = {}
    for line in (TOOLS / "generated.sha256").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ")
        if (not re.fullmatch(r"[a-f0-9]{64}", digest)
                or not re.fullmatch(r"(?:MatchedRuns|EighteenParts)/[A-Za-z0-9_]+\.lean", name)
                or name in entries or name == "MatchedRuns/Core.lean"):
            raise ValueError(f"Bad manifest entry {line}")
        entries[name] = digest
    if len(entries) != 552:
        raise ValueError("Expected 552 entries in the proof manifest")
    return entries


def verify_file(path, digest):
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Unexpected contents of {path}")


def prepare(check=False):
    entries = manifest()
    missing = set()
    for name, digest in entries.items():
        path = LEAN / name
        if path.exists():
            verify_file(path, digest)
        else:
            missing.add(name)
    if missing or check:
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            for group, script in GROUPS.items():
                if check or any(x.startswith(group + "/") for x in missing):
                    subprocess.run([sys.executable, "-I", str(TOOLS / script), temp],
                                   check=True)
                    expected = {p for p in entries if p.startswith(group + "/")}
                    files = {f.relative_to(folder).as_posix()
                             for f in (folder / group).glob("*.lean")}
                    if files != expected:
                        raise ValueError(f"Unexpected module set in {group}")
                    for name in sorted(files):
                        verify_file(folder / name, entries[name])
            if not check:
                for name in sorted(missing):
                    path = LEAN / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    with (folder / name).open("rb") as src, path.open("xb") as dest:
                        shutil.copyfileobj(src, dest)
                    verify_file(path, entries[name])
    print(f"Verified the SHA-256 digests of {len(entries)} generated Lean files.",
          flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="Regenerate in a temporary directory for comparison only")
    prepare(check=parser.parse_args().check)
