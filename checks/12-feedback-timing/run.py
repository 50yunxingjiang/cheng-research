"""Recompute the exact finite calculations and check all published JSON outputs."""
from pathlib import Path
import json,os,sys,hashlib
for var in ("MKL_NUM_THREADS","OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"):
    os.environ[var]="1"
sys.dont_write_bytecode=True
import numpy as np
import pair,examples,cross,panel

def read(f):
    return json.loads(Path(__file__).with_name(f).read_bytes())
def report(name,value):
    if read(name)!=json.loads(json.dumps(value)):
        raise AssertionError(name)
    print(name,'matched',flush=True)
def main():
    if not __debug__:raise RuntimeError("Do not disable assertions")
    report("fixed.json",panel.main())
    report("pair.json",pair.pair())
    report("powers.json",examples.main())
    report("cross.json",cross.main())
    stems=read("lean.json")["sources"]
    for p in ("Cubes.lean","Mismatch.lean"):
        b=Path(__file__).with_name(p).read_bytes().replace(b'\r\n',b'\n')
        assert hashlib.sha256(b).hexdigest()==stems[p]["sha256"]
    print('Both Lean source files match. Use proof.py for compilation.')
if __name__=='__main__':main()
