"""Small exhaustive completions and order statistics, with no public sample loaded."""
import itertools as it
from fractions import Fraction
from paired import *
def powerset(items):
    for k in range(len(items)+1):
        for z in it.combinations(items,k):yield set(z)
def all_perms(v):
    # Enumerate every distinct order once
    if not v:yield ();return
    for x in set(v):
        i=v.index(x)
        for tail in all_perms(v[:i]+v[i+1:]):
            yield (x,)+tail
def completions():
    count=0;choices=('a','b','c')
    for answers in powerset(choices):
        gold=answers or {''}
        for a,b in it.product(['',*choices],repeat=2):
            for up in (False,True):
                if up and not answers:continue
                v=view('r',a,b,gold,up)
                possible={int(a in gold|t)-int(b in gold|t) for t in (powerset(choices) if up else [set()])}
                assert set(range(v.lo,v.hi+1))==possible
                count+=1
    return count
def sizes(limit=9):
    count=0
    for length in range(limit+1):
        for c1 in range(length+1):
            for c2 in range(length-c1+1):
                arr=[1]*c1+[2]*c2+[0]*(length-c1-c2)
                H=c1+c2*2
                times=[[]for _ in range(H+1)]
                for seq in all_perms(arr):
                    times[0].append(0);v=0
                    for j,z in enumerate(seq):
                        for h in range(v+1,v+z+1):times[h].append(j+1)
                        v+=z
                for h,obs in enumerate(times):
                    theory=optimum(length,c1,c2,h)
                    assert theory==(min(obs),max(obs),Fraction(sum(obs),len(obs)))
                    count+=len(obs)
    return count
def audit():
    conditions=[(a,b,c,d) for a,b in it.product(['','a','b'],repeat=2)
                for c in ({''},{'a'},{'b'},{'c'}) for d in (powerset('ab') if c!={''} else [set()])]
    states={(*sum_bounds([view('row',a,b,c,c!={''})]),int(a in c|d)-int(b in c|d))for a,b,c,d in conditions}
    n=0
    for v in it.product(sorted(states),repeat=3):
        rows=[View(str(j),m,l,h) for j,(l,m,h,t) in enumerate(v)]
        out={str(j):t for j,(l,m,h,t) in enumerate(v)}
        x=summarize(rows,out)
        n+=1
        for k in STRATEGIES:
            order=make_order(rows,k)
            assert set(v.key for v in order)==set(v.key for v in rows if v.w)
    return n
if __name__=='__main__':
    print('completions',completions(),'permutation/threshold',sizes(),'three-record boards',audit())
