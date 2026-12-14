"""Generate optional certificates via LP separation. The verifier does not import this file.

For each proposed witness, linear rows require strictly positive means.
Ordering inequalities are weak. Every pruning certificate has nonnegative
integer multipliers, checked before storage. Searches are exploratory.
"""
import math, json, sys, itertools
from fractions import Fraction as Q
from collections import defaultdict, Counter
from functools import lru_cache
from pathlib import Path
from scipy.optimize import linprog
import numpy as np
here=Path(__file__).resolve().parent
def subsets(alphabet,count):return [''.join(z) for z in itertools.combinations(alphabet,count)]
triples=subsets('123456',3)
def features(e):
    return [c+s for c,size in [('H',1),('D',2),('T',3),('F',3)]for s in subsets(e,size)]
def groups(sizes):
    shift=0;parts=[]
    for n in map(int,sizes):
        parts.append('123456'[shift:shift+n]);shift+=n
    assert shift==6
    def key(s):return tuple(len(set(s)&set(p))for p in parts)
    blocks=defaultdict(list)
    for x in triples:blocks[key(x)].append(x)
    return list(blocks.values())
def coefficient(label,sample,unit,cut):
    members=label[1:]
    if label.startswith('S'):
        return int(members[1]in sample)-int(members[0]in sample)
    c=len(set(members)&set(sample))
    if label.startswith('F'):score=[0,1,2,1][c]
    else:score=[0,2,0,-2][c]
    return unit*score-cut
def build(sizes):
    free=sizes=='111111'
    order=tuple('S'+str(j)+str(j+1) for j in range(1,6)) if free else ()
    u,cut=(5,8) if free else (2,3)
    blocks=groups(sizes);allrows=sorted(set(order).union(*(features(e) for e in triples)))
    coef={w:[sum(coefficient(w,s,u,cut)for s in B)for B in blocks]for w in allrows}
    def finished(route):
        return sizes=='123' and {'F456','H1'}<=set(route) and bool(set(route)&{'D24','D25'})
    stats=Counter()
    @lru_cache(None)
    def prune(names):
        cols=np.array([coef[w]for w in names]).T
        mark=[int(not w.startswith('S'))for w in names]
        res=linprog(np.ones(len(names)),A_ub=cols,b_ub=np.zeros(len(blocks)),A_eq=[mark],b_eq=[1],method='highs')
        if res.status==2:return None
        assert res.success
        terms=[Q(float(x)).limit_denominator(100000)for x in res.x]
        den=math.lcm(*(q.denominator for q in terms))
        multipliers={w:int(q*den)for w,q in zip(names,terms)if q}
        assert any(not w.startswith('S')for w in multipliers)
        assert min(multipliers.values())>0
        assert all(sum(coef[w][j]*a for w,a in multipliers.items())<=0 for j in range(len(blocks)))
        return multipliers
    def branch(path,questions):
        if finished(path):
            stats['analytic']+=1
            return 'three'
        best=None
        for e in questions:
            kids={};unresolved=0
            for w in features(e):
                leaf=prune(tuple(sorted(order+path+(w,))))
                kids[w]=leaf
                if leaf is None:unresolved+=1
                if best is not None and unresolved>=best[0]:break
            if best is None or unresolved<best[0]:
                best=(unresolved,e,kids)
                if not unresolved:break
        if not best:raise AssertionError(('uncovered',sizes,path))
        k,e,kids=best
        assert len(kids)==8
        stats['nodes']+=1;stats['leaves']+=8-k
        rest=[q for q in questions if q!=e]
        for w,leaf in kids.items():
            if leaf is None:kids[w]=branch(path+(w,),[q for q in rest if w not in features(q)])
        return [e,kids]
    tree=branch((),[B[0] for B in blocks])
    print(sizes,dict(stats),flush=True)
    return tree
if __name__=='__main__':
    if not __debug__:raise SystemExit('Need assertions.')
    result={size:build(size) for size in ['15','24','33','114','123','222','111111']}
    out=Path(sys.argv[1]) if len(sys.argv)>1 else here/'regenerated.json'
    with out.open('x',encoding='utf-8',newline='\n')as stream:
        json.dump(result,stream,separators=(',',':'));stream.write('\n')
