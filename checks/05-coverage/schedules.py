"""Construct uniform periodic words for steps 1 and d. Integer arithmetic only.
Boundaries apply to the fixed list size. There is no state or record of visits.
"""
from math import gcd
import json
from pathlib import Path

def dpart(d,n):
    v=1
    while gcd(d,n)>1:
        g=gcd(d,n);v*=g;d//=g
    return v
def minimum(n,d):
    if type(n)!=int or type(d)!=int or n<2 or d<2:raise ValueError('require n,d >=2')
    return n+int(gcd(n,d)!=1),n*dpart(d,n)

def plan(n,d,strict=False):
    L,T=minimum(n,d)
    if gcd(n,d)==1:return L,T,lambda t:t%n
    if strict and n==2:raise ValueError('alternation cannot cover even steps')
    if strict and n==d==3:
        w=(0,1,0,1,2,1,2,0,2)
        return 5,9,lambda t:w[t%9]
    if strict and d==n:
        P=n+1
        if P==6:
            entries=(0,2,4,1,5,3)
            inverse=lambda y:entries.index(y)
        else:
            c=2 if P%2 else P//2-1 if P%4==0 else P//2-2
            assert gcd(c,P)==1 and c not in [1,P-1]
            a=pow(c,-1,P)
            inverse=lambda y:(a*y)%P
        def color(t):
            B=t//(n*P);z=inverse(t%P)
            j=(z-B)%P
            return (B+max(j-1,0))%n
        return n+1,n*n*P*P,color
    s=d if strict else T//n
    g=gcd(n,s);b=s//g
    inv=pow(n//g,-1,b) if b>1 else 0
    def color(t):
        h=t%g
        j0=(((t-h)//g)*inv)%b
        if not strict or g<n:
            j=h*b+j0
        elif h==0:
            j=j0
        elif 0<h<n-1 and j0==(-h)%b:
            j=s-h
        else:
            first=b+(h-1)*(b-1)
            j=first+(j0-first)%b
        delta=t-j*n-h
        assert delta%s==0 and 0<=j<s
        return (delta//s)%n
    return L,n*s,color

def inspect_cycle(n,d,strict):
    L,T,f=plan(n,d,strict)
    seq=[f(i) for i in range(T)]
    assert all(f(t+T)==seq[t] for t in [0,1,T-1,T//3])
    worst=[];repeat=[]
    for step in (1,d):
        k=gcd(step,T);length=T//k;assert length%n==0
        peak=0;adj=0
        for phase in range(k):
            first=[None]*n;last=[-1]*n;sizes=[0]*n
            for j in range(length):
                i=(phase+j*step)%T
                y=seq[i]
                assert 0<=y<n
                if last[y]==-1:first[y]=j
                else:peak=max(peak,j-last[y])
                if seq[(i+step)%T]==y:adj+=1
                last[y]=j;sizes[y]+=1
            assert sizes==[length//n]*n
            for x in range(n):peak=max(peak,first[x]+length-last[x])
        assert peak<=L and (not strict or not adj),(n,d,step,peak,L,adj)
        worst.append(peak);repeat.append(adj)
    assert max(worst)==L
    if not strict:
        assert T==next(k for k in range(n,T+1,n) if k//gcd(k,d)%n==0)
        if n==d:assert repeat[0]==n
    return T,worst,repeat

def main():
    total=0;count=0;strict_count=0;strict_total=0;excluded=0;examples=[]
    for n in range(2,65):
        for d in range(2,65):
            T,a,b=inspect_cycle(n,d,False)
            total+=T;count+=1
            if (n,d)in [(3,3),(6,4),(8,6),(7,7),(5,5),(9,18),(6,10),(4,12)]:
                examples.append((n,d,'basic',T,a,b))
            if n==2 and d%2==0:
                try:plan(n,d,True)
                except ValueError:excluded+=1
                else:raise AssertionError('exception was not rejected')
                continue
            if n==d and n>24:continue
            T,a,b=inspect_cycle(n,d,True)
            strict_count+=1;strict_total+=T
            if (n,d)in [(3,3),(6,4),(8,6),(7,7),(5,5),(9,18),(6,10),(4,12)]:
                examples.append((n,d,'strict',T,a,b))
    result={'simple':[count,total],'strict':[strict_count,strict_total],'excluded':excluded,'examples':examples}
    out=Path(__file__).with_name('checked.json')
    text=json.dumps(result,indent=2)+'\n'
    if out.exists():assert text==out.read_text('utf8')
    else:out.write_text(text,'utf8',newline='\n')
    print(result)
if __name__=='__main__':main()
