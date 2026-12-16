"""Exact experiment sets for two-state readers on short streams.
The upper hull allows input-independent mixing of deterministic programs.
"""
from itertools import product,permutations
from fractions import Fraction as F
from math import prod,log,exp,expm1
import json
from pathlib import Path
from collections import defaultdict
def powersum(parts):
    # Each cell of the previous state / next observation table can go to
    # either state. Identical destination mass vectors are deduplicated.
    v={tuple(0 for _ in parts[0])}
    for a in parts:
        v |= {tuple(x+y for x,y in zip(e,a)) for e in v}
    return v
def vertices(n,t,b):
    # State 1 mass given as integer path counts for each live forbidden
    # queue in P, plus its count in Q. The companion masses follow by symmetry.
    states={(0,0)}
    dims=[]
    for s in range(t):
        before=list(permutations(range(n),min(s,b)))
        after={q:j for j,q in enumerate(permutations(range(n),min(s+1,b)))}
        norm=prod(n-min(i,b) for i in range(s))//len(before)
        accum=set()
        for v in states:
            cells=[]
            for y in range(n):
                first=[0]*len(after)
                all_p=[0]*len(after)
                for i,a in enumerate(before):
                    if y in a:continue
                    idx=after[(a+(y,))[-b:]]
                    first[idx]+=v[i];all_p[idx]+=norm
                second=[a-h for a,h in zip(all_p,first)]
                if s==t-1:
                    first=[sum(first)];second=[sum(second)]
                cells.extend((tuple(first+[v[-1]]),tuple(second+[n**s-v[-1]])))
            accum.update(powersum(cells))
        states=accum;dims.append(len(states))
    pd=prod(n-min(i,b)for i in range(t))
    qd=n**t
    return {(F(x,pd),F(y,qd)) for x,y in states},dims
def frontier(pts):
    a={}
    for x,y in pts:a[x]=max(y,a.get(x,F(0)))
    hull=[]
    for x,y in sorted(a.items()):
        while len(hull)>1:
            l,m=hull[-2]
            r,v=hull[-1]
            if (v-m)*(x-r)>(y-v)*(r-l):break
            hull.pop()
        hull.append((x,y))
    def evaluate(p):
        for (x,y),(r,v) in zip(hull,hull[1:]):
            if x<=p<=r:
                return y+(p-x)*(v-y)/(r-x)
        raise AssertionError('missing hull segment')
    for x,y in pts:assert evaluate(x)>=y
    return hull,evaluate
def compute():
    ref=json.loads(Path(__file__).with_name('enumerated.json').read_bytes())['best']
    results=[]
    for q in ref:
        pts,sizes=vertices(q['N'],q['T'],q['b'])
        h,beta=frontier(pts)
        tv=max(y-x for x,y in pts)
        assert tv==F(q['tv']) and beta(0)==F(q['perfect_p'])
        grid=[F(0),F(1,100),F(1,10),F(1,4),F(1,2),F(9,10),F(1)]
        u=[]
        for eta in grid:
            B=beta(eta)
            V=max(y-x for x,y in h+[(eta,B)] if x<=eta)
            assert B>=eta and B-eta<=V<=tv
            u.append([str(eta),str(B),str(V)])
        for s in [1,2,5,14]:
            # Endpoint Renyi tail compared to mixtures via joint convexity.
            def coeff(p,x):return F(0) if p==0 else p*(p/x)**s
            moment=max(coeff(y,x)+coeff(1-y,1-x) for y,x in pts)
            for x,y in h:
                assert (1-y+x)**s*(1+moment)>=1
                if x<1:assert (1-y)**s*moment>=(1-x)**(s+1)
        results.append(dict(n=q['N'],T=q['T'],b=q['b'],sizes=sizes,tv=str(tv),roc=u,
                        hull=[[str(x),str(y)]for x,y in h]))
    return results
def rate(z,beta):
    def c(x):return min(1,2/x)
    d=c(min(beta-1,1+z))
    return 2*d-d*d
def demo():
    res=compute()
    snapshot=[[z,rate(z,6),rate(z,10**9)]for z in [0,1,2,3,4,5,7,19,99]]
    print(sum(t['sizes'][-1]for t in res),res[-2])
    print(snapshot[:6])
    f=Path(__file__).with_name('frontier.json')
    ans=dict(small=res,limits=snapshot)
    if f.exists():assert json.loads(f.read_bytes())==ans
    else:f.write_text(json.dumps(ans,indent=1)+'\n',encoding='utf8')
if __name__=='__main__':demo()
