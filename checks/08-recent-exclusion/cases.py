"""Finite experiments: does the Markovized law reproduce the terminal state?
All probabilities for the small enumeration use integer path counts.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod,log
import json
from pathlib import Path
def optimal(n,t,b):
    # Represent each state by its bit indicator over all input words. Complement
    # at each layer if necessary to put the all-zero word in state 0.
    words=list(product(range(n),repeat=t))
    qden=len(words)
    full=(1<<qden)-1
    p=sum(1<<i for i,w in enumerate(words) if all(a not in w[max(0,j-b):j]for j,a in enumerate(w)))
    pden=p.bit_count()
    assert pden==prod(n-min(j,b)for j in range(t))
    states={0}
    numbers=[]
    for s in range(t):
        obs=[sum(1<<i for i,w in enumerate(words) if w[s]==a) for a in range(n)]
        future=set()
        for z in states:
            parts=[m for h in (z,full^z)for v in obs if (m:=h&v) and not m&1]
            ways=[0]
            for cell in parts:ways+=[x|cell for x in ways]
            future.update(ways)
        states=future
        numbers.append(len(states))
    best=one=0
    for z in states:
        a=(p&z).bit_count()
        c=z.bit_count()
        best=max(best,abs(a*qden-c*pden))
        if a==0:one=max(one,c)
        if a==pden:one=max(one,qden-c)
    return dict(N=n,T=t,b=b,partitions=numbers,tv=str(F(best,pden*qden)),perfect_p=str(F(one,qden)),
                full=str(1-F(pden,qden)))
def compare(n,t,b):
    # The width-two state below remembers the parity of marks on even positions.
    def step(z,i,s):
        return (z^(i%2)) if s%2==0 else (z and i%3!=0)
    def legal(w):return all(a not in w[max(0,j-b):j]for j,a in enumerate(w))
    def visit(w):
        z=0
        for s,i in enumerate(w):z=int(step(z,i,s))
        return z
    pstar={():F(1)}
    gaps=0
    for s in range(t):
        obs=list(product(range(n),repeat=s))
        allowed=[w for w in obs if legal(w)]
        u=F(min(s,b),n)
        p=[[F(0) for i in range(n)]for _ in range(2)]
        for z in (0,1):
            old=[w for w in allowed if visit(w)==z]
            assert F(len(old),len(allowed))==sum(v for w,v in pstar.items() if visit(w)==z)
            if not old:continue
            p[z]=[F(sum(i in w[-b:]for w in old),len(old))for i in range(n)]
            assert sum(p[z])==min(s,b)
        upd={}
        for w,v in pstar.items():
            z=visit(w)
            for i in range(n):
                x=v*(1-p[z][i])/(n*(1-u))
                if x:upd[w+(i,)]=x
        pstar=upd
        assert sum(pstar.values())==1
    terminal=[sum(v for w,v in pstar.items()if visit(w)==z)for z in (0,1)]
    true=[w for w in product(range(n),repeat=t) if legal(w)]
    assert terminal==[F(sum(visit(w)==z for w in true),len(true))for z in (0,1)]
    gaps=sum((v for w,v in pstar.items() if not legal(w)),F(0))
    return dict(n=n,t=t,b=b,terminal=list(map(str,terminal)),outside=str(gaps))
data=[optimal(n,t,b)for n,t in [(2,2),(3,2),(3,3),(4,2),(4,3),(5,2)] for b in range(1,t)]
for item in data:
    assert 0<=F(item['perfect_p'])<=F(item['tv'])<=F(item['full'])
    if item['T']==2 and item['N']%2==0:
        assert F(item['tv'])==F(1,2*(item['N']-1))
modes=[compare(n,t,b)for n in range(2,6) for t in range(2,n+1)for b in range(1,t)]
print('TV vs zero alarms on P:',[(x['N'],x['T'],x['b'],x['tv'],x['perfect_p']) for x in data])
print('regenerated streams',len(modes),'with forbidden paths',sum(F(v['outside'])>0 for v in modes))
p=Path(__file__).with_name('enumerated.json')
out=dict(best=data,regeneration=modes)
if p.exists():assert json.loads(p.read_bytes())==out
else:p.write_text(json.dumps(out,indent=1)+'\n',encoding='utf8')
