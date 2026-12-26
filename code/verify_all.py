"""Run the eight finite checks and compare their standard output to the records.

Use Python 3.12.3 with NetworkX 3.7 for exact reproduction. Each script
can also run on its own. Do not use Python's optimized mode.
"""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TESTS = ("T1", "T2", "Mirror", "T34", "threshold", "profiles", "examples", "switch")


def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for test in TESTS:
        base = ROOT / ("verify_" + test)
        expected = base.with_suffix(".txt").read_text(encoding="utf-8").strip()
        script = base.with_suffix(".py")
        p = subprocess.run([sys.executable, "-B", str(script)], cwd=ROOT,
                           check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8")
        result = p.stdout.strip()
        if result != expected:
            # The version line may differ between compatible Python patch releases.
            trim = lambda s: re.sub(r"\b3\.12\.\d+\b", "3.12", s)
            if trim(result) != trim(expected):
                import difflib
                diff = difflib.unified_diff(expected.splitlines(), result.splitlines(),
                                            fromfile=base.name+".txt", tofile="new")
                raise RuntimeError("\n".join(diff)[:4000])
            print(script.name, "Python patch version changed")
        print("PASS", script.name, "matches recorded output", flush=True)
    print("PASS",len(TESTS),"independent test runs")


if __name__ == "__main__":
    run()
