"""Small exact checks for prefix repeat recovery. No external dependencies.

These compute properties of one construction or of a proof bound, not a
finite-sample optimum. Run python -B prefix.py with Python 3.10 or newer.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, expm1, factorial, perm

def mean(n, t, r, h):
    return Fraction(comb(t,h)-comb(t-r,h), n**(h-1))

def avoid(n, t, r, h):
    """Count strings with no h equal symbols meeting the first r positions.
    Place one label at a time into a pair of labelled sets of positions.
    """
    start={(0,0):1}
    for _ in range(n):
        end=defaultdict(int)
        for (a,b), count in start.items():
            for i in range(min(r-a,h-1)+1):
                y=t-r-b if i==0 else min(t-r-b,h-1-i)
                for j in range(y+1):
                    end[a+i,b+j]+=count*comb(r-a,i)*comb(t-r-b,j)
        start=end
    return start[r,t-r]

def avoid3(n,t,r):
    """Direct formula for the special case h=3. Valid for 0 <= r <= t <= n."""
    total=0
    u=t-r
    for d in range(r//2+1):
        a=r-2*d
        pre=comb(n,d)*comb(n-d,a)*factorial(r)//(2**d)
        ways=sum(comb(a,j)*perm(u,j)*(n-d-a)**(u-j) for j in range(min(a,u)+1))
        total+=pre*ways
    return total

def enumerate_truth(n,t,h):
    """For every prefix length simultaneously, enumerate without a recurrence."""
    hits=[0]*(t+1)
    witnesses=[0]*(t+1)
    for seq in product(range(n),repeat=t):
        future=Counter(seq)
        any_hit=0
        count=0
        for r,label in enumerate(seq,1):
            future[label]-=1
            count+=comb(future[label],h-1)
            if count:
                any_hit=1
            hits[r]+=any_hit
            witnesses[r]+=count
    return hits,witnesses

def verify():
    cases=0
    for n in range(1,7):
        for t in range(n+1):
            for h in range(2,6):
                hits, sums=enumerate_truth(n,t,h)
                for r in range(t+1):
                    c=avoid(n,t,r,h)
                    mu=mean(n,t,r,h)
                    if c+hits[r]!=n**t or mu!=Fraction(sums[r],n**t):
                        raise ArithmeticError((n,t,h,r))
                    if h==3 and c!=avoid3(n,t,r):
                        raise ArithmeticError(('powers',n,t,r))
                    b=list(map(Fraction,(min(i,r) for i in range(t+1))))
                    for _ in range(h-1):
                        b=[sum(b[:i],Fraction(0))/n for i in range(t+1)]
                    if b[t]!=mu:raise ArithmeticError('summation')
                    cases+=1
    return cases

def demo():
    print('small cases:',verify())
    print('N T prefix exact prefix success finite Poisson approximation')
    for k in (2,4,6,8,10,12,16,20,24):
        n,t,r=k**3,2*k**2,k**2//2
        hit=1-Fraction(avoid3(n,t,r),n**t)
        print(n,t,r,f'{float(hit):.10f}',f'{-expm1(-float(mean(n,t,r,3))):.10f}')
    print('limit:',f'{-expm1(-4/3*(1-(3/4)**3)):.10f}')

if __name__=='__main__':demo()
