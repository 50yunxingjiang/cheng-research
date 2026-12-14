"""Recompute the primary score tables and discrete paired uncertainty in paper 03."""
from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import product
import json
def read(n):return json.loads(Path(__file__).with_name(n+'.json').read_bytes())
def tick(vals,fraction):
    # Left inverse of the exact bootstrap distribution on integer sums.
    freq=Counter(vals);dist={0:1}
    for _ in vals:
        new=Counter()
        for x,w in dist.items():
            for y,n in freq.items():new[x+y]+=w*n
        dist=new
    walked=0
    for x,w in sorted(dist.items()):
        walked+=w
        if walked>=fraction*sum(dist.values()):return x
def swapped(a):
    return Fraction(sum(abs(sum(x*s for x,s in zip(a,flips)))>=abs(sum(a)) for flips in product((1,-1),repeat=len(a))),2**len(a))
if not __debug__:raise RuntimeError('Keep assertions enabled')
rows=read('ratings')
for layer,want in {'risk':[19,0,30,34],'dispute':[2,2,2,2],'ordinary':[27,50,52,50],'all':[48,52,84,86]}.items():
    d=[r for r in rows if layer=='all' or r[0]==layer]
    result=[len(d)]+[sum(sum(t[k]) for t in d)for k in (2,3,4)]
    print(layer,result)
    assert result==want
assert [sum(r[k][0]==r[k][1] for r in rows)for k in (2,3,4)]==[48,44,44]
d=[r for r in rows if r[0]=='risk']
assert sum(sum(r[2])==0 and sum(r[3])==2 for r in d)==13
raw=[]
for k,want in [(3,(30,24,35,Fraction(1,64))),(4,(4,-3,10,Fraction(1,2)))]:
    x=[sum(r[k])-sum(r[k-1])for r in d]
    assert set(r[1] for r in rows)==set(range(8))
    batches=[sum(v for v,r in zip(x,d)if r[1]==b)for b in range(8)]
    assert sum(batches)==sum(x)
    stat=sum(x),tick(x,Fraction(1,40)),tick(x,Fraction(39,40)),swapped(batches)
    assert stat==want
    print('vote difference and interval, denominator 38',stat)
    raw.append(stat[-1])
assert [2*raw[0],max(2*raw[0],raw[1])]==[Fraction(1,32),Fraction(1,2)]
dual=read('dual')
assert len(dual)==192 and sum(r[4]!=r[5]for r in dual)==96
for b,f,a,s,p,g,*verdicts in dual:
    assert p==int(a==s) and g==int(a==f)
    assert verdicts==[p,g]*3
first=read('first-task');second=read('second-task')
assert len(first)==720 and len(second)==960
assert sum(v!=r[2]for r in first for v in r[4:6])==1
assert all(r[2]==r[6]==r[7]for r in first)
assert all(r[3]==r[4]==r[5]for r in second)
print('All checks passed. The two timing experiments had no final errors.')
