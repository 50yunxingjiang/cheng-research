"""Small coding values and pointwise error separation. Python 3.10+."""
from itertools import combinations,product
from collections import Counter
def maxcode(m):
    # A nonempty code can be translated to contain 0.
    best=[0];seen=0
    def grow(chosen,rest):
        nonlocal best,seen
        seen+=1
        if len(chosen)>len(best):best=chosen
        while rest and len(chosen)+len(rest)>len(best):
            x=rest[-1];rest=rest[:-1]
            grow(chosen+[x],tuple(y for y in rest if (x^y).bit_count()>=3))
    grow([0],tuple(i for i in range(1<<m)if i.bit_count()>=3))
    return best,seen
def words(n):
    rep=range(n)
    return [sum(1<<i for i in pair) for pair in combinations(rep,2)]
def submasks(x):
    v=x
    while v:
        yield v;v=(v-1)&x
    yield 0
def local_patterns(i,j):
    dep_i=tuple(submasks(j&~i));dep_j=tuple(submasks(i&~j))
    base=tuple(submasks(i|j))
    ans=set()
    for ai in product((0,1),repeat=len(dep_i)):
        for aj in product((0,1),repeat=len(dep_j)):
            u=dict(zip(dep_i,ai));v=dict(zip(dep_j,aj))
            diff=tuple(s for s in base if u[s&~i]!=v[s&~j])
            if diff:ans.add(diff)
    return ans
def check(n,e,c):
    mult=[(e+1)//2+int(e%2==0 and x.bit_count()%2==0)-int(x in c) for x in range(1<<n)]
    assert min(mult)>=0 and sum(mult)==(e+1)*(1<<(n-1))-len(c)
    best=10**8;calls=0
    for i in words(n):
        for j in words(n):
            if j<i:continue
            pat=local_patterns(i,j)
            for mask in submasks(((1<<n)-1)&~(i|j)):
                for diff in pat:
                    calls+=1;best=min(best,sum(mult[mask|s]for s in diff))
    assert best==2*e+1
    # Every pair of projected indices at distance 1 or 2 has enough weight.
    for i in range(n):
        free=1<<i
        base=[a for a in range(1<<n) if a&free==0]
        for a,b in combinations(base,2):
            if (a^b).bit_count()<3:assert mult[a]+mult[a|free]+mult[b]+mult[b|free]>=2*e+1
    return calls
def run():
    count=0
    for n,a in enumerate([1,1,2,2,4,8],2):
        code,checked=maxcode(n-1)
        assert a==len(code)
        c={x*2+(x.bit_count()%2)for x in code}
        assert all((x^y).bit_count()>=4 for x,y in combinations(c,2))
        cases=0
        for e in range(1,7):cases+=check(n,e,c)
        count+=cases
        print(n,a,(1<<n)-a,cases,sorted(c),checked,flush=True)
    print('Total local supports checked',count)
if __name__=='__main__':run()
