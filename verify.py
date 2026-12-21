"""Compile the library and audit all its compiled local declarations."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
lib = "LeanHeisenbergDerivation"
lake = ["lake", *sys.argv[1:]]
subprocess.run(lake + ["build", lib], cwd=root, check=True)
run = subprocess.run(lake + ["env", "lean", "-DwarningAsError=true", "Audit.lean"],
                     cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
sys.stdout.buffer.write(run.stdout)
run.check_returncode()
seen = {line.split()[-1] for line in run.stdout.decode("utf8").splitlines()
        if "AUDITED_MODULE " in line}
expected = {lib} | {".".join(p.relative_to(root).with_suffix("").parts)
                    for p in (root / lib).rglob("*.lean")}
if seen != expected:
    raise SystemExit(f"Audit coverage mismatch: {seen ^ expected}")
print("All local modules audited.")
