"""Compile both exact compatible import closures; audit all local declarations."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
lib = "LeanHeisenbergDerivation"
neutral = lib + ".TauCetiComparison"
lake = ["lake", *sys.argv[1:]]
subprocess.run(lake + ["build", lib, neutral], cwd=root, check=True)
# The existing Physlib and Tau Ceti uncertainty libraries expose the same
# LinearPMap.IsClosed.closure_eq name. Their modules must not be co-imported.
# Each complete closure is audited in a fresh elaborator with strict warnings;
# union coverage must still equal every local source module exactly.
seen = set()
for audit in ["Audit.lean", "AuditTauCeti.lean"]:
    run = subprocess.run(lake + ["env", "lean", "-DwarningAsError=true", audit],
                         cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.buffer.write(run.stdout)
    run.check_returncode()
    audited = {line.split()[-1] for line in run.stdout.decode("utf8").splitlines()
               if "AUDITED_MODULE " in line}
    required = lib if audit == "Audit.lean" else neutral
    if required not in audited:
        raise SystemExit(f"Missing required root audit {required}")
    seen.update(audited)
expected = {lib} | {".".join(p.relative_to(root).with_suffix("").parts)
                    for p in (root / lib).rglob("*.lean")}
if seen != expected:
    raise SystemExit(f"Audit coverage mismatch: {seen ^ expected}")
print("All local modules audited across both independent import closures.")
