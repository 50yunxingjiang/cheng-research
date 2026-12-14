"""Exact verification of the six-record, three-fault result. Standard library only.

Input is untrusted proof data. Every node names one three-set and branches
on all eight positive witnesses. A leaf is an integer linear contradiction,
or a specified surviving case on the (1,2,3) partition. A verifier need
not query the solver, replay its path selection or assume its accuracy.
"""
from itertools import combinations, product
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json,sys

labels='123456'
samples=[''.join(k)for k in combinations(labels,3)]
def distinct(pairs):
    d=dict(pairs)
    assert len(d)==len(pairs)
    return d
def vertices():
    # 3 coordinate lower faces, 7 planes sum(y_j : j in B)=1.
    planes=[tuple(int(i==k)for i in range(3))+(0,) for k in range(3)]
    planes+=[s+(1,)for s in product(range(2),repeat=3)if any(s)]
    def det(a):
        (x,y,z),(p,q,r),(u,v,w)=a
        return x*(q*w-r*v)-y*(p*w-r*u)+z*(p*v-q*u)
    corners=set()
    for c in combinations(planes,3):
        d=det([v[:3]for v in c])
        if not d:continue
        values=tuple(Q(det([row[:i]+(row[3],)+row[i+1:3]for row in c]),d)for i in range(3))
        if all(0<=v<=1 for v in values):corners.add(values)
    assert corners==set(product(range(2),repeat=3))|{(Q(1,2),)*3}
    return corners
corners=vertices()
def names(E):
    assert E in samples
    result={}
    for y in corners:
        if not any(y):continue
        active=''.join(i for i,a in zip(E,y)if a)
        key=('F'if Q(1,2)in y else ' HDT'[len(active)])+active
        result[key]={i:v for i,v in zip(E,y)if v}
    assert len(result)==8
    return result
weights={k:v for E in samples for k,v in names(E).items()}
@lru_cache(None)
def value(key,B,rho):
    y=weights[key]
    mass=sum(y.get(i,0)for i in B)
    return rho*mass-max(0,mass-1)
def strata(spec):
    out=[];j=0
    for size in spec:
        out.append(labels[j:j+int(size)])
        j+=int(size)
    assert j==6
    return out
def cells(spec):
    partition=strata(spec)
    blocks={}
    for B in samples:
        state=tuple(sum(i in G for i in B)for G in partition)
        blocks.setdefault(state,[]).append(B)
    return blocks
def check(spec,tree):
    free=(spec=='111111')
    goal=Q(2,5)if free else Q(3,8)
    # At rho=1/2 the integer rows in the file use scale 20 for arbitrary
    # designs, 8 for the fixed partitions. The order constraints use unit scale.
    scale=20 if free else 8
    order={'S'+a+b for a,b in zip(labels,labels[1:])}if free else set()
    orbits=list(cells(spec).values())
    def score(term,B):
        if term in order:
            return int(term[2]in B)-int(term[1]in B)
        return scale*(value(term,B,Q(1,2))-goal)
    coeff={w:tuple(sum(score(w,B)for B in orbit)/Q(len(orbit))for orbit in orbits)
           for w in set(weights)|order}
    counts=Counter()
    def verify(node,path,used):
        if node=='three':
            assert spec=='123' and 'H1'in path and 'F456'in path and ('D24'in path or 'D25'in path)
            counts['analytic']+=1
        elif isinstance(node,dict):
            assert all(k in path or k in order for k in node)
            assert set(node)&path
            assert all(type(x)is int and x>0 for x in node.values())
            assert all(sum(x*coeff[k][j]for k,x in node.items())<=0 for j in range(len(orbits)))
            counts['linear']+=1
        else:
            assert isinstance(node,list)and len(node)==2
            E,children=node
            assert E in samples and E not in used and set(children)==set(names(E))
            counts['branches']+=1
            for w,v in children.items():verify(v,path|{w},used|{E})
    verify(tree,set(),set())
    assert counts['linear']+counts['analytic']==1+7*counts['branches']
    return dict(counts)
def exact(plan,rho):
    assert sum(plan.values())==1 and all(k in samples and v>=0 for k,v in plan.items())
    return min(max(sum(value(w,B,rho)*p for B,p in plan.items())for w in names(E))for E in samples)
def symmetric(spec,law):
    table=cells(spec)
    return {B:p/len(table[s])for s,p in law.items()for B in table[s]}
def surviving_case():
    # The weighted sum of the three necessary inequalities, divided by rho,
    # has coefficients affine in x=1/rho. Both endpoints suffice.
    for x in (2,3):
        rho=Q(1,x)
        for edge in ('D24','D25'):
            for cell,block in cells('123').items():
                def expected(w):
                    return sum(value(w,B,rho)for B in block)/len(block)/rho
                value_sum=(3-x)*expected('H1')+6*expected(edge)+2*expected('F456')
                assert value_sum==9-x-(x if cell[1]==1 or cell==(0,2,1) else 0)
def constructions():
    uniform={B:Q(1,20)for B in samples}
    two=symmetric('24',{(2,1):Q(1)})
    four=symmetric('1122',{(0,0,1,2):Q(2,5),(1,0,0,2):Q(1,5),(1,1,0,1):Q(2,5)})
    assert set(four)=={'356','456','156','125','126'}
    cycle={u:Q(1,5) for u in ('126','236','346','456','156')}
    grid={Q(i,40)for i in range(21)}|{Q(1,3),Q(1,11),Q(7,16)}
    for r in sorted(grid):
        assert exact(uniform,r)==max(r/2,3*r/4-Q(1,40))
        assert exact(two,r)==3*r/4
        assert exact(four,r)==exact(cycle,r)==4*r/5
        if r>=Q(1,3):
            t=2*r/(11*r-1)
            three=symmetric('123',{(0,0,3):t,(1,0,2):3*t,(1,2,0):1-4*t})
            assert exact(three,r)==r*(9*r-1)/(11*r-1)
    return len(grid)
def main():
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    f=Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).with_name('trees.json')
    data=json.loads(f.read_bytes(),object_pairs_hook=distinct)
    assert set(data)=={'15','24','33','114','123','222','111111'}
    counts=Counter()
    for k,v in data.items():
        stats=check(k,v);print(k,stats);counts.update(stats)
    surviving_case()
    print('vertices',len(corners),'rates',constructions(),'certificates',dict(counts))
if __name__=='__main__':main()
