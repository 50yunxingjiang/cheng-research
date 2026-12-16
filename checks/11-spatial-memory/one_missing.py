"""One missing point from m=n+1 positions in a Euclidean ball.

First reading error at most old, second at most new, common known bounds.
All coordinates use exact rationals. Only the binary record is retained.
The graph records give a worst-case rate proof, not a compact practical
implementation at moderate precision. Space between two calls is counted.
"""
from fractions import Fraction as F
from collections import deque
from math import ceil,isqrt

def ensure(claim):
    if not claim:
        raise ValueError("invalid observation or message")

def number(x):
    ensure(isinstance(x,(int,F,str)) and not isinstance(x,bool))
    return F(x)

def sqrt_ceiling(q):
    v=isqrt(q.numerator//q.denominator)
    return v+int(v*v<q)

def nearest(x):
    return (x+F(1,2))//1

def norm2(x):
    return sum(v*v for v in x)

def diff(x,y):
    return tuple(u-v for u,v in zip(x,y,strict=True))

def dot(x,y):
    return sum(u*v for u,v in zip(x,y,strict=True))

def blend(x,y,t=F(1,2)):
    return tuple((1-t)*u+t*v for u,v in zip(x,y,strict=True))

class Record:
    def __init__(self,v=0):
        self.value=v
        self.product=1
    def push(self,x,size):
        ensure(0<=x<size)
        self.value+=self.product*x
        self.product*=size
    def take(self,size):
        self.value,x=divmod(self.value,size)
        self.product*=size
        return x
    def vector(self,x,S,L):
        for t in x:
            self.push(nearest(t*S)+L,2*L+1)
    def read_vector(self,d,S,L):
        return tuple(F(self.take(2*L+1)-L,S) for _ in range(d))

def forest(data,sigma):
    # A breadth-first tree is all we need, even if a better tree exists.
    m=len(data)
    adjacency=[[]for i in range(m)]
    for i in range(m):
        for j in range(i):
            if norm2(diff(data[i],data[j])) <= (2+2*sigma)**2:
                adjacency[i].append(j)
                adjacency[j].append(i)
    def reach(start,adj):
        prior={start:None}
        queue=deque([start])
        while queue:
            here=queue.popleft()
            for nxt in adj[here]:
                if nxt not in prior:
                    prior[nxt]=here
                    queue.append(nxt)
        return here,prior
    unseen=set(range(m))
    components=[]
    while unseen:
        v,back=reach(min(unseen),adjacency)
        unseen.difference_update(back)
        tree={i:[]for i in back}
        for i,k in back.items():
            if k is not None:
                tree[i].append(k);tree[k].append(i)
        t,parents=reach(v,tree)
        order=[]
        while t is not None:
            order.append(t)
            t=parents[t]
        components.append((sorted(tree),order))
    return components

def midpoint(x):
    m=len(x)
    ensure(m>0)
    return blend(x[(m-1)//2],x[m//2])

class OneLost:
    def __init__(self,d,n,B,old,new,rho):
        ensure(type(d) is int and type(n) is int and d>=2 and n>=1)
        B,old,new,rho=map(number,(B,old,new,rho))
        g=old+new
        ensure(B>0 and min(old,new)>=0 and 0<rho<=g)
        self.d=d
        self.m=n+1
        self.n=n
        self.gamma=g
        self.goal=min(B/2,old+n*g+rho)
        self.simple=self.goal==B/2
        self.R=R=(B/2+old)/g
        self.e=e=rho/g
        self.sigma=F(1,10000*n**3)
        self.tau=F(1,16*n)
        self.rough=d/self.sigma
        self.bound=ceil(R*self.rough)
        self.broad=sqrt_ceiling(d*(d-1)/e)
        self.broad_cap=ceil(self.broad*R)
        self.thin=2/e
        self.thin_cap=ceil(self.thin*(R+1))
        self.scale=sqrt_ceiling(2*n*(d-1)/e)
        self.plane=4*n/e
        self.plane_cap=sqrt_ceiling(R**2*d*self.plane**2)
        self.short=2*d
        self.short_cap=ceil(R*self.short)
        self.options={
            "components":(2*self.bound+1)**(d*self.m),
            "single":(2*self.bound+1)**d,
            "lens":d*(2*self.broad_cap+1)**(d-1)*(2*self.thin_cap+1),
            "plane":n*d*(2*self.scale+1)**(d-1)*(2*self.plane_cap+1)*(2*self.short_cap+1)**(2*d),
        }
        if self.simple:self.options={"ball":1}
        self.states=sum(self.options.values())
        self.bits=(self.states-1).bit_length()
        self.width=(self.bits+7)//8
    def normed(self,x):
        ensure(len(x)==self.d)
        return tuple(number(v)/self.gamma for v in x)

    def encode(self,past,describe=False):
        ensure(len(past)==self.m)
        data=sorted(map(self.normed,past))
        ensure(all(norm2(x)<=self.R**2 for x in data))
        r=Record()
        mode=self.decision(data,r)
        base=0
        for key,space in self.options.items():
            if mode==key:break
            base+=space
        ensure(key==mode and r.product==space)
        b=(base+r.value).to_bytes(self.width,"little")
        return (b,mode) if describe else b

    def decision(self,data,r):
        if self.simple:return 'ball'
        n=self.n;d=self.d
        rough=[tuple(nearest(x*self.rough)/self.rough for x in row) for row in data]
        components=forest(rough,self.sigma)
        if len(components)>1:
            for row in rough:r.vector(row,self.rough,self.bound)
            return "components"
        path=[data[i] for i in components[0][1]]
        if len(path)<self.m:
            r.vector(midpoint(path),self.rough,self.bound)
            return "single"

        span=diff(path[-1],path[0])
        b=blend(path[0],path[-1])
        if norm2(span)<=(2*n-self.tau)**2:
            r.vector(blend(midpoint(path),b,F(1,4*n)),self.rough,self.bound)
            return "single"

        for i in range(n):
            v=diff(path[i+1],path[i])
            if norm2(v)>(2+self.e/(2*n))**2:
                # Orient the path so its largest normal component is positive.
                j=max(range(d),key=lambda t:abs(v[t]))
                if v[j]<0:
                    path=path[::-1]
                    i=n-1-i
                    v=diff(path[i+1],path[i])
                r.push(i,n)
                r.push(j,d)
                w=[F(1)]*d
                for k in range(d):
                    if k!=j:
                        label=nearest(v[k]*self.scale/v[j])
                        r.push(label+self.scale,2*self.scale+1)
                        w[k]=F(label,self.scale)
                tag=nearest(dot(w,blend(path[i],path[i+1]))*self.plane)
                r.push(tag+self.plane_cap,2*self.plane_cap+1)
                for ix,x in enumerate(path):
                    val=dot(w,x)-tag/self.plane
                    ensure((val>0)==(ix>i) and val**2>norm2(w))
                for section in (path[:i+1],path[i+1:]):
                    r.vector(midpoint(section),self.short,self.short_cap)
                return "plane"
        j=max(range(d),key=lambda t:abs(span[t]))
        r.push(j,d)
        ans=list(b)
        for i in range(d):
            if i!=j:
                v=nearest(b[i]*self.broad)
                r.push(v+self.broad_cap,2*self.broad_cap+1)
                ans[i]=F(v,self.broad)
                ans[j]-=span[i]/span[j]*(ans[i]-b[i])
        z=nearest(ans[j]*self.thin)
        r.push(z+self.thin_cap,2*self.thin_cap+1)
        ans[j]=z/self.thin
        ensure(all(norm2(diff(ans,x))<=(n+self.e)**2 for x in data))
        return "lens"

    def read(self,data,now):
        ensure(len(now)==self.n and isinstance(data,bytes) and len(data)==self.width)
        y=[self.normed(p)for p in now]
        saved=int.from_bytes(data,"little")
        ensure(saved<self.states)
        for key,space in self.options.items():
            if saved<space:break
            saved-=space
        r=Record(saved)
        p=self.select(key,r,y)
        ensure(r.product==space and not r.value)
        return tuple(t*self.gamma for t in p)

    def select(self,key,r,y):
        d=self.d
        if key=="ball":
            return (F(0),)*d
        if key=="single":
            return r.read_vector(d,self.rough,self.bound)
        if key=="components":
            old=[r.read_vector(d,self.rough,self.bound) for _ in range(self.m)]
            parts=forest(old,self.sigma)
            deficits=[len(g) for g,path in parts]
            for t in y:
                hits=[j for j,(g,path) in enumerate(parts)
                      if any(norm2(diff(old[i],t))<=(1+self.sigma)**2 for i in g)]
                ensure(len(hits)==1)
                deficits[hits[0]]-=1
            ensure(all(a in (0,1)for a in deficits) and sum(deficits)==1)
            return midpoint([old[i] for i in parts[deficits.index(1)][1]])
        if key=="lens":
            j=r.take(d)
            p=[F(0)]*d
            for i in range(d):
                if i!=j:
                    p[i]=F(r.take(2*self.broad_cap+1)-self.broad_cap,self.broad)
            p[j]=(r.take(2*self.thin_cap+1)-self.thin_cap)/self.thin
            return p
        ensure(key=="plane")
        before=r.take(self.n)+1
        j=r.take(d)
        v=[F(1)]*d
        for i in range(d):
            if i!=j:v[i]=F(r.take(2*self.scale+1)-self.scale,self.scale)
        threshold=(r.take(2*self.plane_cap+1)-self.plane_cap)/self.plane
        anchors=[r.read_vector(d,self.short,self.short_cap)for _ in range(2)]
        nobs=sum(dot(t,v)<threshold for t in y)
        ensure(nobs in (before,before-1))
        return anchors[int(nobs==before)]
