"""Finite counts and the two limiting curves in the six-direction example.
The large rows count guaranteed state budgets, not executed physical trials."""
from math import log2,log,exp,fsum,comb
from fractions import Fraction
import json

def H(x):
    if x<=0 or x>=1:return 0.
    return -x*log2(x)-(1-x)*log2(1-x)
def limit(x):
    first=(log2(3)-1.5)/2
    if x<=first:return 3+2*x
    if x>=1/6:return log2(9)
    lo,hi=1/3,1/2
    for _ in range(64):
        v=(lo+hi)/2
        if H(v)+v<log2(3)-2*x:lo=v
        else:hi=v
    return log2(3)+H(hi)+1-hi
def graph():
    # A mesh bound: on [1/3,1/2] the slopes of both candidates are at most 2 in absolute value.
    z=9000
    A=[(log2(3)+H(x)+1-x,1+2*H(x))for x in [1/3+i/(6*z)for i in range(z+1)]]
    out=[]
    for i in range(41):
        t=i/200
        a=limit(t);b=max(min(u,v+2*t)for u,v in A)
        assert -1.e-12<=a-b<=1/(3*z)+1.e-12
        out.append(dict(exponent=t,rate=a,grid=b))
    return out
def width(n):
    """Use slack 1/n, the common table count in the main proof,
    and the smallest binomial cutoff with omitted mass <= 1/(8n).
    Replace a bin by the next power of two if it is smaller than an exact index.
    """
    U=3**n;A=9**n;V=6**n
    S=64*n*n
    assert 16*n*1.6>n*log(36)
    exact=uniform=chosen=mass=0;cut=-1
    j=1<<n;d=1
    switches=[0,0,0]
    for k in range(n+1):
        cells=U*j
        assert cells*4**k==d*V
        if n<=128:assert j==comb(n,k)*2**(n-k)and d==comb(n,k)*2**k
        L=1<<((64*(n+1)*n*j*d-1).bit_length())
        price=min(cells,S*L)
        if price<cells:switches[0]+=1
        exact+=cells;uniform+=price
        if 8*n*(U-mass)>U:
            mass+=j;chosen+=price;cut=k;switches[1]+=int(price<cells)
        switches[2]+=1
        if k<n:
            j=j*(n-k)//(2*(k+1))
            d=d*2*(n-k)//(k+1)
    assert exact==A and mass*8*n>=U*(8*n-1)
    assert U<=chosen<=uniform<=exact
    assert (4*n+1)*U<=4*(n+1)*mass
    return dict(n=n,cutoff=cut,exact_bits=(exact-1).bit_length(),
                uniform_bits=(uniform-1).bit_length(),variable_bits=(chosen-1).bit_length(),
                by_hash_uniform=switches[0],by_hash_variable=switches[1])
def finite():
    for n in range(1,12):
        # Compute multiplicities by a direct product expansion.
        levels={(0,0):1}
        for step in range(n):
            u={}
            for (i,j),w in levels.items():
                for d in (0,1,2):
                    k=(i+int(d==2),j+int(d==1))
                    u[k]=u.get(k,0)+w
            levels=u
        assert sum(levels.values())==3**n
        assert all(sum(w for (d,z),w in levels.items() if d==k)==comb(n,k)*2**(n-k)for k in range(n+1))
    return dict(budgets=[width(n)for n in [6,16,64,128,256,512,1024,2048,4096,8192]],
              tradeoff=graph(),uniform_kinks=[(log2(3)-1.5)/2,1/6],
              variable_rate=log2(9)-1/3,full_rate=log2(9))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without optimization')
    print(json.dumps(finite(),indent=1,sort_keys=True,allow_nan=False))
