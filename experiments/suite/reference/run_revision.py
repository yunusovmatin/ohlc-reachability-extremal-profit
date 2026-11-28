"""Replay reference suites and targeted revision checks; standard library."""
from pathlib import Path
import subprocess,sys
if not __debug__: raise RuntimeError("Do not disable assertions")
root=Path(__file__).resolve().parent
for script in ("run_all.py","audit_regressions.py"):
    subprocess.run([sys.executable,"-B",str(root/script)],cwd=root,check=True)
print("Reference replay and revision regressions: PASS")
