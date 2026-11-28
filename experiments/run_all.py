"""Reproduce the fixed paper experiments in a temporary copy, using Python's standard library."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import shutil
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def replay():
    if not __debug__:
        raise RuntimeError("Run without -O. These checks use assertions.")
    with TemporaryDirectory(prefix="ohlc-replay-") as temp:
        work = Path(temp)
        shutil.copytree(HERE/"suite", work/"suite")
        for name in ("np_oracle.py", "check_admissibility.py"):
            shutil.copy2(HERE/name,work/name)
        env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
        for script in ("suite/run_unified.py", "np_oracle.py", "check_admissibility.py"):
            run([sys.executable,"-B",str(work/script)],cwd=work,env=env,check=True)
        def summary(group):
            result=read(work/"suite"/group/"VERIFICATION.json")
            return {k:result[k] for k in ("passed","counts","guard_counts") if k in result}
        ref=read(work/"suite/reference/RUN_RESULTS.json")
        section={k:ref[k] for k in ("legacy_counts","phase6_counts","phase61_tests","phase62_tests","consolidation_regressions")}
        return {"status":"PASS","rectangles_hardness_counted":section,
            "extrema":summary("phase8-extremal-profit-2026-11-03"),
            "rounding":summary("phase8r-rounding-audit-2026-11-03"),
            "direct_tick_hardness":read(work/"NP_ORACLE_RESULTS.json"),
            "admissibility":read(work/"ADMISSIBILITY_RESULTS.json")}


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,help="Optional path for JSON results")
    args=parser.parse_args()
    data=replay()
    if args.output:
        args.output.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print("PASS: fixed rectangle, hardness, certificate, extremal, rounding and admissibility checks.")
