"""Run the finite checks in an empty directory. No external packages."""
import json
from math import isclose
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
def compare(a,b,label):
    if isinstance(b,float):
        if isinstance(a,(int,float))and isclose(a,b,rel_tol=1e-11,abs_tol=1e-11):return
    elif type(a) is type(b):
        if isinstance(b,dict):
            if set(a)!=set(b):raise ValueError(label+' keys')
            for x in a:compare(a[x],b[x],label+'.'+x)
            return
        if isinstance(b,list):
            if len(a)!=len(b):raise ValueError(label+' length')
            for i,(x,y) in enumerate(zip(a,b)):compare(x,y,label+'['+str(i)+']')
            return
        if a==b:return
    raise ValueError((label,a,b))

def main():
    if not __debug__:raise RuntimeError('run without optimization')
    with TemporaryDirectory()as temp:
        for key in ('cells','six','reader','prices'):
            script=ROOT/(key+'.py')
            shutil.copyfile(script,Path(temp)/script.name)
            out=subprocess.run([sys.executable,'-I','-B',script.name],cwd=temp,check=True,capture_output=True)
            compare(json.loads(out.stdout),json.loads((ROOT/(key+'.json')).read_bytes()),key)
            print(key,'verified')
if __name__=='__main__':main()
