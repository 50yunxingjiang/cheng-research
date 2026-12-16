"""Reproduce four independent finite controls using only the standard library."""
from pathlib import Path
import subprocess,tempfile,sys,json,math,shutil
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parent
def compare(a,b):
    if isinstance(a,float):
        assert isinstance(b,float) and math.isclose(a,b,rel_tol=1e-10,abs_tol=1e-12)
    elif isinstance(a,dict):
        assert a.keys()==b.keys()
        for k in a:compare(a[k],b[k])
    elif isinstance(a,list):
        assert len(a)==len(b)
        for x,y in zip(a,b,strict=True):compare(x,y)
    else:assert a==b
def main():
    if not __debug__:raise ValueError('assertions required')
    with tempfile.TemporaryDirectory(prefix='recent-memory-') as path:
        w=Path(path)
        for name,record in [('cases.py','enumerated.json'),('frontier.py','frontier.json'),
                            ('anchors.py','anchors.json'),('lag-law.py','lag-law.json')]:
            shutil.copyfile(ROOT/name,w/name)
            r=subprocess.run([sys.executable,'-B','-X','utf8',name],cwd=w,check=True,capture_output=True)
            a=json.loads((w/record).read_bytes())
            compare(a,json.loads((ROOT/record).read_bytes()))
            print(name,'matched')
        x=json.loads((w/'frontier.json').read_bytes())
        assert x['small'][-2]['roc'][3]==['1/4','9/16','5/16']
        assert sum(z['sizes'][-1]for z in x['small'])==1282
        a=json.loads((w/'anchors.json').read_bytes())
        assert sum(F(z['drift'])>0 for z in a['checks'])==18 and a['impulses']==1060
        assert sum(z['pairs']for z in a['checks'])==1204
        print('All four controls reproduced.')
if __name__=='__main__':main()
