"""Replay the fixed mathematical configurations; Python standard library."""
from pathlib import Path
import json,subprocess,sys
if not __debug__:raise RuntimeError("Do not use Python -O")
ROOT=Path(__file__).resolve().parent
stages=[
 ("reference", "run_revision.py"),
 ("phase8-extremal-profit-2026-11-03", "verify.py"),
 ("phase8r-rounding-audit-2026-11-03", "verify_audit.py"),
]
for group,script in stages:
 subprocess.run([sys.executable,"-B",script],cwd=ROOT/group,check=True)
for group in ("phase8-extremal-profit-2026-11-03","phase8r-rounding-audit-2026-11-03"):
 got=json.loads((ROOT/group/"VERIFICATION.json").read_text(encoding="utf-8"))
 expected=json.loads((ROOT/"recorded"/(group+".json")).read_text(encoding="utf-8"))
 for key in ("counts",):
  assert got[key]==expected[key],(group,key)
 if "guard_counts" in expected:assert got["guard_counts"]==expected["guard_counts"]
 assert got["passed"]
print("Unified replay: all mathematical counts and fixed configurations reproduced.")
