"""Verify the Lean project and standalone proof from this checkout."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
RESULTS = (
    "Shuf.Gaps.at_most_six",
    "Shuf.Gaps.minimum_ones",
    "Shuf.goal_ten",
    "Shuf.Potential.sharp_cone",
    "Shuf.Potential.abundant",
    "Shuf.conjecture_iff",
)
SINGLE = ("EightOnes.Gaps.at_most_six", "EightOnes.minimum_ones")


def call(*args, capture=False):
    return subprocess.run(
        args, cwd=ROOT, check=True, stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None, text=True, encoding="utf-8"
    ).stdout


def audit(source, names):
    # Re-elaborate the file and request the dependency lists from Lean itself.
    with tempfile.TemporaryDirectory() as td:
        filename = Path(td) / "Audit.lean"
        with filename.open("w", encoding="utf-8", newline="\n") as f:
            f.write(source + "\n")
            for name in names:
                f.write(f"#print axioms {name}\n")
        report = call("lake", "env", "lean", str(filename), capture=True)
    for name in names:
        line = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
        if not line or set(line[1].split(", ")) - AXIOMS:
            raise RuntimeError(f"Unverified axiom list for {name}\n{report}")
        print(line[0], flush=True)


def main():
    version = call("lean", "--version", capture=True)
    if "version 4.33.1," not in version:
        raise RuntimeError("Run from the root of this Lean 4.33.1 project with elan.")
    print(version.strip(), flush=True)
    lean = ROOT / "Lean"
    single = ROOT / "standalone" / "EightOnes.lean"
    for path in [*lean.rglob("*.lean"), single]:
        if re.search(r"\b(sorry|sorryAx|admit|native_decide|unsafe)\b|(?m:^\s*axiom\s+)", path.read_text("utf-8")):
            raise RuntimeError(f"Unexpected placeholder or primitive in {path.name}")
    call("lake", "build")
    audit("import TwoCuts", RESULTS)
    audit(single.read_text(encoding="utf-8"), SINGLE)
    print("Both formalizations checked.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        if error.stdout:
            print(error.stdout, file=sys.stderr)
        raise
