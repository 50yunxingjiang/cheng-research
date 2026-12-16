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
    "hundred.py":"hundred.json",
    "steps.py":"steps.json",
    "testslots.py":"slots.json",
    "verify.py":"verified.json",
    "thresholds.py":"thresholds.json",
}
MODULES = ("digits.py","translation.py","words.py","slots.py","coarse.py",
           "reader.py","one.py","relay.py","stairs.py")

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
            if got!=known:
                raise AssertionError(f"{script} output does not match {expected}")
            h=hashlib.sha256(json.dumps(got,sort_keys=True).encode()).hexdigest()
            print(script,"verified",h[:16],flush=True)
        actual=invoke(folder,"reader.py")
        if not actual.startswith("dfa68e828c4266537bc38b851201 ") or not actual.endswith(
            "['5000001/1000000', '230001000001/1000000', '230005000001/1000000', '230009000001/1000000', '720560000001/1000000']"
        ):
            raise AssertionError("byte example changed")
        remaining=sorted(p.name for p in Path(folder).iterdir())
        if remaining!=sorted((*MODULES,*SCRIPTS)):
            raise AssertionError("unexpected runtime output")
        print("byte example verified, all five comparisons passed")

if __name__=="__main__":
    main()
