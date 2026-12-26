"""Regenerate both proof tables in memory, then replay independent tests."""
from pathlib import Path
from subprocess import run
from sys import executable
from os import chdir

ROOT = Path(__file__).resolve().parent
chdir(ROOT)
import generate, capout, validate
for filename, mod in [('Cert.lean', generate),('GapTable.lean',capout)]:
    result = mod.gen()
    if (ROOT.parent / 'Lean' / filename).read_bytes() != result.encode('utf-8'):
        raise RuntimeError(f'{filename} differs from regenerated table')
    print('Exact regeneration',filename,flush=True)
validate.verify(9,8)
for script in ('test_solver.py','table.py'):
    run([executable, '-u', script],check=True)
print('All computational checks completed.')
