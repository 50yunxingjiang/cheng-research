"""Exhaustive small instances, direct probability checks and an optional independent linear program."""
from design import *
from itertools import product
from pathlib import Path
import json,sys
rates=(F(0),F(1,5),F(1,4),F(1,2),F(3,4),F(1))
def exact():
    probability_checks=0;tail_checks=0;global_checks=0
    for n in range(1,11):
        for k in range(n+1):
            for m in range(1,n+1):
                for t in range(k+1):
                    # Directly enumerate samples by the number of errors placed inside the prefix.
                    for p_count in range(max(0,m-n+t),min(m,t)+1):
                        error=set(range(p_count))|set(range(t,t+m-p_count))
                        counts=Counter(p_count+sum(i in error for i in sample)for sample in combinations(range(t,n),k-t))
                        norm=sum(counts.values());probability_checks+=norm
                        w={j:F(c,norm)for j,c in counts.items()}
                        assert dict((i+p_count,p)for i,p in xlaw(n-t,k-t,m-p_count))==w
                        for r in rates:
                            q=worst(n,k,m,t,r)
                            assert q['hit']==1-miss(n,k,m,t)
                            assert q['hit']<=1-w.get(0,0)
                            assert q['independent']<=1-sum(p*(1-r)**j for j,p in w.items())
                            if p_count==0:
                                mu=sum(z*p for z,p in w.items())
                                dual=max([F(0)]+[(r*mu-sum(max(z-c,0)*p for z,p in w.items()))/c for c in range(1,m+1)])
                                assert dual==q['marginal']
                            else:assert q['marginal']<=r
                            tail_checks+=1
            if n>=2:
                for r in rates:
                    p,h,L=global_two(n,k,r)
                    assert p==global_two(n,k,r,False)[0]
                    assert p==evaluate_plan(n,mixture(n,k,h,L),r)
                    global_checks+=1
    return [probability_checks,tail_checks,global_checks]
def optimization():
    checked=0
    for n in range(2,33):
        for k in range(1,n):
            for r in (F(1,7),F(1,3),F(1,2),F(7,8),F(1)):
                assert global_two(n,k,r)[0]==global_two(n,k,r,False)[0]
                checked+=1
    return checked
def example():
    out={'exhaust':exact(),'binary_vs_scan':optimization()}
    settings=[(5,2,F(1,4)),(5,3,F(1,2)),(100,50,F(1,2)),(100,50,F(3,4)),(575,115,F(1,2))]
    out['two']=[[n,k,str(r),*[str(v)for v in global_two(n,k,r)],str(worst(n,k,2,0,r)['marginal'])]for n,k,r in settings]
    out['rates']=[[n,k,m,t,*map(str,worst(n,k,m,t,F(1,2)).values())]for n,k,m,t in [(100,50,5,10),(5,3,2,0),(5,3,2,1),(5,3,2,2)]]
    out['fixed']=[[n,k,m,t,str(1-miss(n,k,m,t)),str(1-miss(n,k,m,t+1)),str(switch_probability(n,k,m,F(19,20))[1])]for n,k,m,t in [(100,50,5,10),(575,115,23,52)]]
    return out
def lp():
    # Variables are masses for each labelled K-subset and one bound z.
    # For every set H, require rho*pi_i >= z on H. For each pair
    # outside H, rho*(pi_i+pi_j) - pi_ij >= z. No symmetry here.
    from scipy.optimize import linprog
    import numpy as np
    count=0;systems=0;gap=0;infeasible=0
    for n in range(2,8):
        for k in range(1,n):
            S=list(combinations(range(n),k))
            table=np.array([[int(i in s) for s in S]for i in range(n)],dtype=float)
            for r in [F(1,4),F(1,2),F(3,4),F(1)]:
                best=0.
                for mask in range(1<<n):
                    high=[i for i in range(n)if mask>>i&1]
                    low=[i for i in range(n)if i not in high]
                    W=[float(r)*table[i] for i in high]
                    W.extend(float(r)*(table[i]+table[j])-table[i]*table[j]for i,j in combinations(low,2))
                    A=np.column_stack((-np.array(W),np.ones(len(W))))
                    obj=np.zeros(len(S)+1);obj[-1]=-1
                    res=linprog(obj,A_ub=A,b_ub=np.zeros(len(W)),A_eq=[np.r_[np.ones(len(S)),0]],b_eq=[1],bounds=(0,None),method='highs')
                    count+=1
                    if res.status==2:
                        infeasible+=1
                        continue
                    assert res.success,(n,k,r,mask,res.message)
                    best=max(best,-res.fun)
                diff=abs(best-float(global_two(n,k,r)[0]));gap=max(diff,gap);systems+=1
                assert diff<1e-8,(n,k,r,diff)
    return {'labelled_programs':count,'infeasible':infeasible,'parameter_sets':systems,'max_abs':gap}
if __name__=='__main__':
    if not __debug__:raise ValueError('do not disable assertions')
    if '--lp' in sys.argv:print(json.dumps(lp(),indent=2))
    else:
        ans=example()
        out=Path(__file__).with_name('values.json')
        if out.exists():assert ans==json.loads(out.read_bytes())
        else:out.write_text(json.dumps(ans,indent=2)+'\n','utf8',newline='\n')
        print(ans)
