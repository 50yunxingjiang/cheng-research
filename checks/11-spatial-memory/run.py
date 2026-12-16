"""Replay deterministic integer and rational checks using Python >=3.10."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import hashlib
import json
import sys
import shutil

HERE = Path(__file__).resolve().parent
SCRIPTS = {
    "pair_test.py":"verified.json",
    "lower.py":"counts.json",
    "chain_test.py":"chain.json",
    "arc.py":"arc.json",
    "area.py":"area.json",
}
MODULES = ("two.py","one_missing.py")

def invoke(folder,script):
    run=subprocess.run([sys.executable,"-E","-s","-B",script],
                       text=True,capture_output=True,cwd=folder)
    if run.returncode or run.stderr:
        raise RuntimeError(f"{script}: {run.stderr[-1400:]}")
    return run.stdout.strip()

def main():
    if sys.version_info < (3,10):
        raise RuntimeError("Python 3.10 or later required")
    with TemporaryDirectory() as folder:
        for name in (*MODULES,*SCRIPTS):
            shutil.copyfile(HERE/name,Path(folder)/name)
        for script,expected in SCRIPTS.items():
            got=json.loads(invoke(folder,script))
            known=json.loads((HERE/expected).read_bytes())
            if script=="pair_test.py":
                (Path(folder)/expected).write_text(json.dumps(got), encoding="utf8")
            if script=="area.py":
                # libm differences affect only the displayed dimension.
                for actual,stored in zip(got["construction"],known["construction"],strict=True):
                    if abs(actual.pop("dimension")-stored.pop("dimension"))>1e-13:
                        raise AssertionError("displayed dimension")
            if got!=known:
                raise AssertionError(f"{script} output does not match {expected}")
            h=hashlib.sha256(json.dumps(got,sort_keys=True).encode()).hexdigest()
            print(script,"verified",h[:16],flush=True)
        remaining=sorted(p.name for p in Path(folder).iterdir())
        if remaining!=sorted((*MODULES,*SCRIPTS,'verified.json')):
            raise AssertionError("unexpected runtime output")
        print("all five comparisons passed")

if __name__=="__main__":
    main()
