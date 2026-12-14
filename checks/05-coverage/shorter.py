"""Short periods at equal step and alphabet size, plus independent gap checks."""
from math import gcd
from itertools import groupby
from pathlib import Path
import json
from schedules import plan
def short(n,q=None):
    if n<4:raise ValueError('use the small cases')
    if q is None:
        q=next((i for i in range(2,n)if gcd(i,n+1)==1),None)
    if q is None:
        return plan(n,n,True)
    if not 2<=q<n or gcd(q,n+1)!=1:raise ValueError('unavailable template')
    T=q*n*n
    inv=pow(n+1,-1,T)
    return n+1,T,lambda t:(inv*t%T)//(q*n)

def verify(n,q):
    L,T,f=short(n,q)
    # Check every gap for every color. No sampling.
    seq=[f(i) for i in range(T)]
    for stride in (1,n):
        for start in range(stride):
            points=[[] for _ in range(n)]
            size=T//stride
            for i in range(size):
                points[seq[(start+i*stride)%T]].append(i)
            for p in points:
                assert len(p)*n==size
                assert all(2<=y-x<=L for x,y in zip(p,p[1:]+[p[0]+size]))
    return T
def double_shapes(n):
    T=2*n*n;cells=[[]for _ in range(n)];cells[0]=[0]
    occupied=[0]
    def step():
        remaining=2*n-len(occupied)
        if not remaining:
            g=T-occupied[-1]
            if g!=n and 2<=g<=n+1:yield tuple(occupied)
            return
        for j in range(2,n+2):
            if j==n:continue
            t=occupied[-1]+j
            if not (remaining*2<=T-t<=remaining*(n+1)):continue
            row=cells[t%n]
            if len(row)==2 or (row and abs(t-row[0]-n*n)>n):continue
            if any(v and len(v)==1 and v is not row and v[0]+n*(n+1)<=t for v in cells):continue
            if any(not v and v is not row and t>=n*(n+1)for v in cells):continue
            row.append(t);occupied.append(t)
            yield from step()
            row.pop();occupied.pop()
    expected=tuple([n+1]*(2*n-3)+[2,n-1,2])
    counts=0
    for words in step():
        gaps=tuple(b-a for a,b in zip(words,words[1:]+(T,)))
        assert any(gaps[i:]+gaps[:i]==expected for i in range(2*n))
        counts+=1
    assert counts==2*n
    return counts

def caps():
    periods=starts=0
    for n in range(4,49):
        for q in range(2,n):
            if gcd(q,n+1)!=1:continue
            starts+=verify(n,q);periods+=1
    examples={}
    for n in [4,5,6,7,8,9,10,11,12]:
        L,T,f=short(n)
        lengths=[sum(1 for _ in g)for k,g in groupby(f((n+1)*j)for j in range(2*T))]
        examples[n]=[L,T,max(lengths),double_shapes(n)]
    table={'templates':periods,'residues':starts,'examples':examples}
    f=Path(__file__).with_name('short.json')
    value=json.dumps(table,indent=2)+'\n'
    if f.exists():assert f.read_text('utf8')==value
    else:f.write_text(value,'utf8',newline='\n')
    print(table)
if __name__=='__main__':caps()
