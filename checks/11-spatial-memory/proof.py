"""Compile four sources from scratch in an environment containing Mathlib."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import re
from tempfile import TemporaryDirectory

ORDER = ["Axial","Plane","Chains","Weighted"]
EXPECTED = {"propext","Classical.choice","Quot.sound"}
HERE = Path(__file__).resolve().parent

def main():
    lean=os.environ.get("LEAN","lean")
    version=subprocess.check_output([lean,"--version"],text=True,encoding="utf-8")
    if "version 4.23.0," not in version:
        raise RuntimeError("Use Lean and mathlib 4.23.0")
    ledger={}
    with TemporaryDirectory() as temp:
        folder=Path(temp).resolve()
        dirs=[str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
        env={**os.environ,"LEAN_PATH":os.pathsep.join([str(folder)]+dirs)}
        for stem in ORDER:
            file=stem+".lean"
            raw=(HERE/file).read_bytes()
            s=raw.decode("utf-8")
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b",s):
                raise RuntimeError("unexpected declaration in "+file)
            (folder/file).write_bytes(raw)
            proc=subprocess.run([lean,"-j1","-DwarningAsError=true","-o",str(folder/(stem+".olean")),file],
                                text=True,encoding="utf-8",capture_output=True,cwd=folder,env=env)
            if proc.returncode!=0 or proc.stderr:
                raise RuntimeError(proc.stdout[-2200:]+proc.stderr[-1200:])
            verified=[]
            for tag,assumptions in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",proc.stdout):
                ms={x.strip() for x in assumptions.split(",")}
                if not ms.issubset(EXPECTED):
                    raise ValueError((tag,ms))
                verified.append(tag)
            if len(verified)!=s.count("#print axioms ") or not verified:
                raise ValueError((stem,proc.stdout))
            ledger[file]=dict(checked=verified,sha256=hashlib.sha256(raw).hexdigest())
    out=dict(version="4.23.0",checked_axioms=sorted(EXPECTED),sources=ledger)
    if (HERE/"lean.json").exists():
        saved=json.loads((HERE/"lean.json").read_bytes())
        if saved!=out:
            raise ValueError("checked names or source bytes have changed")
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
