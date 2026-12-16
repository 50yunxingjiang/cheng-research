"""Check the small-range and finite-width certificates over sorted integer bags.
This file includes no camera, network or model inputs. It is a combinatorial check.
"""
from itertools import product,combinations_with_replacement,groupby
from math import ceil,log2,comb
from collections import Counter
import json

def sections(z):
    start=0
    for key,p in groupby(z):
        h=sum(1 for _ in p)
        yield start,start+h,key
        start+=h

def signature(x,n,L,F):
    # x is in the finest cells. The big-cell sequence is included explicitly.
    # Separate the proof of coloring from this reconstruction check.
    m=len(x);w=max(1,n//2)
    A=[i//L for i in x]
    R=[i%L for i in x]
    B=tuple(i//w for i in A); counts=Counter(B)
    lo=[j*L*w for j in B]
    hi=[min(F,(j+1)*L*w-1) for j in B]
    tracked=[False]*m
    for i,h,b in sections(B):
        if any(counts[j]>=w for j in (b-1,b,b+1)):
            for t in range(i,h):
                lo[t]=A[t]*L
                hi[t]=min(hi[t],lo[t]+L-1)
                tracked[t]=True
        if h-i<w:
            hole=next(a for a in range(b*w,b*w+h-i+1) if a not in A[i:h])
            pivot=sum(a<hole for a in A)
            if pivot:hi[pivot-1]=min(hi[pivot-1],hole*L-1)
            if pivot<m:lo[pivot]=max(lo[pivot],(hole+1)*L)
    marks=[]
    for i in range(m):
        if not tracked[i]:marks.append(None);continue
        s=R[i]>F%L
        marks.append((A[i]-i,s))
        if s:lo[i]=max(lo[i],A[i]*L+F%L+1)
        else:hi[i]=min(hi[i],A[i]*L+F%L)
    stages=[(u,v)for u,v,k in sections(marks)if k is not None and v-u>n]
    J=sum((v-u)//(n+1)for u,v in stages)
    G=F//L-J*n;assert G>=0
    P=L if G>0 else F%L+1
    X=ceil(P/max(2.,log2(P)))
    regular=0;single=0;drop=0;stops=[]
    for a,b in stages:
        for j in range(a+n,b,n+1):
            begin=j-n
            assert all(A[t]==A[begin]+t-begin for t in range(begin,j+1))
            assert min(R[begin:j+1])>=0 and max(R[begin:j+1])<P
            if b==a+n+1:
                z=R[a];end=R[b-1];regular+=1
                if z-end>=X:
                    z=(z//X)*X
                    assert end<=z<=R[a]
                    drop+=1
                    stops.append(('large',A[a],A[b-1],z))
                else:stops.append(('plain',A[a],A[b-1],z))
            else:
                z=R[j];single+=1;stops.append(('boundary',A[begin],A[j],z))
            for i in range(max(j-n,a),min(j+n+1,b)):
                old=A[i]*L
                if R[i]>=z:lo[i]=max(lo[i],old+z+(R[i]>z))
                if R[i]<=z:hi[i]=min(hi[i],old+z-(R[i]<z))
    assert len(stops)==J and single<=2*G
    for l,u in zip(stops,stops[1:]):
        if l[0]==u[0]=='plain'and l[2]==u[1]:assert u[3]>=l[3]-X
    for i in range(1,m):lo[i]=max(lo[i],lo[i-1])
    for i in range(m-1,0,-1):hi[i-1]=min(hi[i-1],hi[i])
    assert all(l<=q<=b for l,q,b in zip(lo,x,hi))
    for p in range(m):
        for end in range(p,min(m,p+n+1)):
            if end>p and lo[end]>hi[end-1]+L:break
            assert hi[end]-lo[p]<=n*L,(x,n,L,lo,hi,p,end)
    return J,G,drop,int(any(not a for a in tracked))

def small():
    result=[]
    for m,n,L,F in [(3,1,3,17),(4,1,4,17),(4,1,4,8),(4,1,4,11),
        (5,2,3,17),(6,2,3,12),(6,2,3,13),(6,2,3,17),
        (5,3,3,16),(6,4,2,19),(7,5,1,14),(7,6,1,12)]:
        counts=Counter()
        for x in combinations_with_replacement(range(F+1),m):
            j,g,s,left=signature(x,n,L,F)
            counts['total']+=1;counts['near']+=int(g==0 and j>=1)
            counts['fall']+=int(s>0);counts['omitted']+=left
        assert counts['total']==comb(F+m,m)
        result.append(dict(m=m,n=n,L=L,F=F,**counts))
    return result

def tight():
    cases=0;drop=0;tails=0
    for n in [1,2,4,7]:
        for j in [1,2,3,4]:
            for L in (3,5,11,29,501):
                for cap in (0,1,L//2,L-1):
                    F=j*n*L+cap
                    grid=sorted(set([0,cap//2,cap]))
                    for values in product(grid,repeat=j+1):
                        x=[]
                        for i in range(j):
                            x.extend((i*n+t)*L+round(((n-t)*values[i]+t*values[i+1])/n)
                                     for t in range(n+1))
                        J,G,s,left=signature(x,n,L,F)
                        assert (J,G)==(j,0)
                        cases+=1;drop+=s;tails+=int(s==0)
    return dict(tests=cases,drop_pivots=drop,plain_only=tails)

def main():
    z=small()
    return dict(cases=z,checked=sum(t['total']for t in z),saturated=sum(t['near']for t in z),
             declines=sum(t['fall']for t in z),small_cells_omitted=sum(t['omitted']for t in z),edge=tight())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions off')
    print(json.dumps(main(),indent=1,sort_keys=True))
