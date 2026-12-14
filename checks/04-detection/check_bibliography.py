"""Recompute the bibliographic counts from error flags and frozen candidate orders."""
from pathlib import Path
from fractions import Fraction as Q
import json
from design import xlaw, most_priority

def read(name):return json.loads(Path(__file__).with_name(name+'.json').read_bytes())
if not __debug__:raise RuntimeError('Enable assertions')
data=read('bibliography');reference=read('review_values')
for year in ['2020','2021']:
    rows=data[year]['outcomes'];n=len(rows);m=sum(x[0]for x in rows)
    ref=reference['selection'][year]
    k=n//5;assumed=(n+24)//25;t=most_priority(n,k,assumed,Q(19,20))
    assert n==ref['n']==575 and m==ref['faults'] and t==52
    assert Q(m*k,n)==Q(ref['uniform'])
    for method,order in data[year]['order'].items():
        assert sorted(order)==list(range(n))
        prefix=sum(rows[j][0]for j in order[:t]);pure=sum(rows[j][0]for j in order[:k])
        law=list(xlaw(n-t,k-t,m-prefix))
        mean=sum((prefix+x)*w for x,w in law)
        def pct(q):
            s=Q(0)
            for x,w in law:
                s+=w
                if s>=q:return x+prefix
        assert [prefix,str(mean),pure,pct(Q(1,40)),pct(Q(39,40))]==ref['reviews'][method]
        print(year,method,'hybrid',mean,'ranked',pure)
for year in ['2019','2026']:
    rows=data[year]['outcomes']
    def col(j):return sum(row[j]for row in rows)
    caught=sum(z[0]*z[1] for z in rows)
    v=dict(n=len(rows),wrong=col(0),flag=col(1),caught=caught,spurious=col(1)-caught,empty=col(2),wrongLocal=col(3),removed=col(4),lost=col(5))
    assert v==reference['venue'][year]
    print(year,v)
