"""A finite capacity obstruction for the six-direction, two-action problem."""
from itertools import combinations,product
import json
axis=(3,12,48)
def check():
    # Collapse each opposite pair present in a response set: delete both.
    # Large sets contain a full perpendicular plane, and are not used here.
    family=set()
    for s in range(1,64):
        if any(s&(63^a)==63^a for a in axis):continue
        for a in axis:
            if (s&a)==a:s^=a
        if s:family.add(s)
    assert len(family)==26
    counts=[0]*7
    def test(F,j):
        directions=[1<<i for i in range(6) if i//2==j]
        other=[1<<i for i in range(6) if i//2!=j]
        first=all(any(s&u and not s&v for s in F)for u,v in product(directions,other))
        second=all(any(s&axis[j]and not s&(u|v) for s in F)for u,v in combinations(other,2))
        return first,second
    for F in combinations(sorted(family),5):
        counts[0]+=1
        for j in range(3):
            first,second=test(F,j)
            if first:counts[2*j+1]+=1
            if not(first and second):break
            counts[2*j+2]+=1
    assert counts[-1]==0
    assert all(all(test([1<<i for i in range(6)],j))for j in range(3))
    # Complete acceptance tables, with uniform choice among active relations.
    schemes=[]
    for n in range(1,4):
        masks=set();accepted=[]
        for u in range(6):
            A=([63] if n==1 else [(21<<(u%2)),(21<<(1-u%2))] if n==2
               else [1<<u,1<<(u^1),63^axis[u//2]])
            masks.update(A)
            for v in range(6):
                accepted.append(sum(int(s>>v&1)for s in A))
                row=0 if u==v else 1 if u^1==v else 2
                if row<n:assert A[row]>>v&1
        assert set(accepted)=={1}
        schemes.append(dict(states=len(masks),chosen=n,pairs=len(accepted),hits_each=accepted[0]))
    return dict(reduced_sets=len(family),successive_filter_counts=counts,tables=schemes)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without optimization')
    print(json.dumps(check(),indent=1,sort_keys=True))
