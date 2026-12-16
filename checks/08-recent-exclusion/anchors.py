"""Check conditional state marginals and the weak-coordinate expansion exactly."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json
def kernel(z,y,t,v):
    return (v*(y+1)+(1+v//3)*z+(z+1)*(y+2)*(1+t)+(v+t)//2)%3
def prob_update(d,f):
    dest=defaultdict(F)
    for x,p in d.items():
        for y,c in f(x):dest[y]+=p*c
    return dict(dest)
def measure(d,f):
    result=defaultdict(F)
    for x,p in d.items():result[f(x)]+=p
    return dict(result)
def transition(n,b,t):
    k=min(t,b)
    def tr(w):
        for y in range(n):
            if y not in w[-k:] or k==0:yield w+(y,),F(1,n-k)
    return tr
def check(n,b,T,H,v):
    def zpath(x):
        r=[0]
        for j,y in enumerate(x):
            r.append(kernel(r[-1],y,j,v))
        return tuple(r)
    real={():F(1)};aug={(0,):F(1)};plain={(0,):F(1)}
    drift=F(0);pairs=0
    for t in range(T):
        def key(w):return w[::H],w[-1]
        def single(w):return w[-1]
        nxt=prob_update(real,transition(n,b,t));trueZ=measure(nxt,zpath)
        def lifted(d,grp):
            # The kernel is computed only under the original source.
            trans=defaultdict(lambda:defaultdict(F))
            for r,p in trueZ.items():trans[grp(r[:-1])][r[-1]]+=p
            def tr(x):
                items=trans[grp(x)];tot=sum(items.values())
                return [(x+(z,),p/tot)for z,p in items.items()]
            return prob_update(d,tr)
        aug=lifted(aug,key);plain=lifted(plain,single)
        assert measure(trueZ,key)==measure(aug,key)
        assert measure(trueZ,single)==measure(plain,single)
        # The state at the next step jointly with the block-start states.
        def data(w):return w[:-1:H],w[-1]
        a=measure(trueZ,data);z=measure(plain,data)
        assert a==measure(aug,data)
        pairs+=len(a)
        drift=max(drift,sum(abs(a.get(k,0)-z.get(k,0)) for k in set(a)|set(z))/2)
        real=nxt
    return dict(n=n,b=b,T=T,H=H,rule=v,pairs=pairs,drift=str(drift))
def linear(n,b,t):
    k=lambda l:min(b,l)
    delta=F(b,n-b)
    c=[F(0)]*(t+1)
    for l in range(t,0,-1):
        c[l]=int(l>t-b)-sum((c[j]/(n-k(j-1)) for j in range(l+1,min(t,l+b)+1)),F(0))
        assert abs(c[l])<=delta**((t-l)//b)/(1-delta)
    back=[]
    for j in range(1,t+1):
        weight=c[j]+sum((c[l]/(n-k(l-1))for l in range(j+1,min(t,j+b)+1)),F(0))
        back.append(weight)
    assert back==[int(j>t-b) for j in range(1,t+1)]
    # Separate forward construction of an impulse response.
    for i in range(1,t+1):
        h=[F(0)]
        for l in range(1,t+1):
            h.append(int(l==i)-sum(h[-k(l-1):],F(0))/(n-k(l-1)))
        assert sum(h[-b:])==c[i]
    return t
def main():
    y=[check(5,2,7,H,v)for H in (2,3,4) for v in range(6)]
    x=sum(linear(n,b,t) for n in (8,17,113) for b in (1,2,3,5) if 3*b<=n for t in (1,3,7,12,28,55))
    out=dict(checks=y,impulses=x)
    f=Path(__file__).with_name("anchors.json")
    if f.exists():assert out==json.loads(f.read_bytes())
    else:f.write_text(json.dumps(out,indent=1)+'\n',encoding='utf8')
    print(len(y),sum(a['pairs']for a in y),sum(F(a['drift'])>0 for a in y),max(F(a['drift'])for a in y),x)
if __name__=='__main__':main()
