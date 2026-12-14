"""Worst-case scores with limited loss of preliminary reference validity.
Margins are integers per row; enrolled forecasts and normalization are fixed.
"""
from dataclasses import dataclass
from itertools import combinations,product
from collections import Counter
from paired import view
from run import read_all,output
from pathlib import Path

@dataclass(frozen=True)
class Row:
    key: str
    base: int
    low: int
    high: int
    same: bool=False
    def __post_init__(self):
        if not(-1<=self.low<=self.base<=self.high<=1):raise ValueError(self)
        if self.same and (self.low!=0 or self.high!=0):raise ValueError('same implies no difference')
    def sign(self,s):
        if s==1:return self
        if s==-1:return Row(self.key,-self.base,-self.high,-self.low,self.same)
        raise ValueError('invalid orientation')
    @property
    def damage(self):return self.low+int(not self.same)
    def breach(self,z):
        if not isinstance(z,int) or z not in (-1,0,1) or (self.same and z):raise ValueError('impossible verified margin')
        return int(not self.low<=z<=self.high)

def top(budget,a,b):
    if budget<0:raise ValueError('reviewed data exceed exception budget')
    doubles=min(budget,b)
    return 2*doubles+min(budget-doubles,a)
def static_bound(rows,reviewed,budget):
    # return the exact feasible endpoints, no presumption of continuous support between them
    k=budget-sum(row.breach(reviewed[row.key]) for row in rows if row.key in reviewed)
    if k<0:raise ValueError('reviewed data exceed exception budget')
    endpoints=[]
    for s in (1,-1):
        free=[v.sign(s) for v in rows if v.key not in reviewed]
        damage=sorted([v.damage for v in free],reverse=True)
        z=s*sum(reviewed.values())+sum(v.low for v in free)
        endpoints.append(s*(z-sum(damage[:k])))
    return endpoints
def dual_lower(rows,reviewed,budget):
    used=sum(row.breach(reviewed[row.key]) for row in rows if row.key in reviewed)
    if used>budget:raise ValueError('budget exceeded')
    return max(sum((reviewed[t.key] if t.key in reviewed else t.low-max(0,t.damage-c)) for t in rows)-(budget-used)*c for c in range(3))
def certificate(rows,truth,budget,minimum):
    """Shortest review set certifying score >= minimum for this completion.
    Also usable with truth=initial margins to plan a review if all labels stay unchanged.
    """
    if len({r.key for r in rows})!=len(rows) or {r.key for r in rows}!=set(truth):raise ValueError('key mismatch')
    if sum(r.breach(truth[r.key]) for r in rows)>budget:raise ValueError('budget exceeded')
    if sum(truth.values())<minimum:return None
    best=None
    for c in range(3):
        g=[[] for _ in range(5)]
        level=-budget*c
        for r in rows:
            a=r.low-max(0,r.damage-c)
            z=truth[r.key];level+=a
            inc=z-a+c*r.breach(z)
            assert 0<=inc<=4
            if inc:g[inc].append(r.key)
        selected=[]
        for w in range(4,0,-1):
            if level>=minimum:break
            need=min(len(g[w]),(minimum-level+w-1)//w)
            selected+=g[w][:need];level+=w*need
        if level>=minimum and (best is None or len(selected)<len(best[0])):
            best=(selected,c)
    assert best is not None
    assert static_bound(rows,{key:truth[key] for key in best[0]},budget)[0]>=minimum
    return best

class State:
    def __init__(self,rows,budget):
        self.free={r.key:r for r in rows};self.budget=budget
        assert len(self.free)==len(rows)
        self.lower=sum(r.low for r in rows);self.upper=sum(r.high for r in rows)
        self.down=Counter(r.damage for r in rows);self.up=Counter(r.sign(-1).damage for r in rows)
        self.observed=0
    def range(self):
        return [self.lower-top(self.budget,self.down[1],self.down[2]),self.upper+top(self.budget,self.up[1],self.up[2])]
    def reveal(self,key,z):
        r=self.free[key];breach=r.breach(z)
        if breach>self.budget:raise ValueError('excess exception')
        self.budget-=breach
        self.lower+=z-r.low;self.upper+=z-r.high
        self.down[r.damage]-=1;self.up[r.sign(-1).damage]-=1
        self.observed+=1
        del self.free[key]
def gather():
    base,_=read_all();rows=[];truth={};did={}
    for q in base:
        a=q['model']['BERT'];b=q['model']['nlnet'];id=q['qid']
        r=view(id,a,b,{q['refs'][0]},q['can_add'])
        rows.append(Row(id,r.margin,r.lo,r.hi,a==b))
        truth[id]=int(a in q['refs'])-int(b in q['refs'])
    return rows,truth
def basic_order(rows):
    # Order fixed by initial evidence. Even fixed but different outputs can need verification when budget>0.
    return sorted((r for r in rows if not r.same),key=lambda t:(t.low==t.base,t.low==t.high,-t.damage))
def run_case(rows,y,k,threshold):
    # Test the binary proposition A-B > threshold.
    correct=sum(y.values())>threshold
    sign=1 if correct else -1
    target=threshold+1 if correct else -threshold
    best,lam=certificate([t.sign(sign) for t in rows],{i:sign*z for i,z in y.items()},k,target)
    s=State(rows,k)
    begin=s.range()
    assert begin==static_bound(rows,{},k) and dual_lower(rows,{},k)==begin[0]
    order=basic_order(rows);old=None
    ysum=sum(y.values())
    for r in order:
        lower,upper=s.range()
        if lower>threshold or upper<=threshold:break
        s.reveal(r.key,y[r.key])
        new=s.range()
        assert lower<=new[0]<=ysum<=new[1]<=upper
    end=s.range()
    assert (end[0]>threshold)==correct and (end[1]<=threshold)==(not correct)
    actual={i:v for i,v in y.items()if i not in s.free}
    assert static_bound(rows,actual,k)==end and dual_lower(rows,actual,k)==end[0]
    assert len(best)<=s.observed
    return dict(errors=k,tau=threshold,yes=correct,initial=begin,minimum=len(best),lam=lam,order=s.observed,end=end)
def edge(rows,y):
    table={}
    # Holding the original hybrid prefix fixed, reprice one possible error in another record.
    todo=[r for r in rows if r.low!=r.high]
    p=sorted(todo,key=lambda t:(t.low==t.base,t.low-t.high))
    for n in (635,680):
        if n==680:p=sorted(todo,key=lambda t:t.low==t.base)
        known={r.key:y[r.key]for r in p[:n]}
        ranges=[static_bound(rows,known,k)for k in [0,1,2,12,119]]
        worst=max((x for x in rows if x.key not in known),key=lambda t:t.damage)
        assert ranges[1][0]==ranges[0][0]-worst.damage
        table[str(n)]={'ranges':ranges,'loss':worst.damage,'row':rows.index(worst)+1}
    return table
def main():
    v,t=gather();n=len(v)
    out={'fixed_prefix':edge(v,t),'examined':[run_case(v,t,b,tau)for tau in [0,n//100,n*2//100,n*3//100]for b in [0,1,(n+999)//1000,(n+99)//100]]}
    output('sensitivity.json',out)
    print(out['fixed_prefix'])
    for x in out['examined']:print(x)
if __name__=='__main__':main()
