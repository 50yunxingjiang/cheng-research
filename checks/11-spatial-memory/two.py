"""Two-point memory in a Euclidean ball. Coordinates and operations are rational.

Write either a point in a common lens or a separating plane and small
residue classes. The later observation is a single vector. No lookup table.
"""
from fractions import Fraction as Q
from math import ceil, isqrt

def ok(condition):
    if not condition:
        raise ValueError("input, parameters, or record outside the model")

def number(x):
    ok(isinstance(x,(int,Q,str)) and not isinstance(x,bool))
    return Q(x)

def up_root(x):
    u=isqrt(x.numerator//x.denominator)
    return u+int(u*u<x)

def nearest(x):
    return (x+Q(1,2))//1

def inner(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def square(x):
    return inner(x,x)

def tangent(x,v):
    factor=inner(x,v)/square(v)
    return tuple(q-t*factor for q,t in zip(x,v,strict=True))

def unwrap(x,tag,q):
    return tag+q*nearest((x-tag)/q)

class Word:
    def __init__(self,bits=0):
        self.value=bits
        self.count=1

    def put(self,val,base):
        ok(0<=val<base)
        self.value+=self.count*val
        self.count*=base

    def get(self,base):
        self.value,v=divmod(self.value,base)
        self.count*=base
        return v

class TwoPoints:
    def __init__(self,d,B,old,new,rho):
        B,old,new,rho=map(number,(B,old,new,rho))
        ok(type(d) is int and d>=2 and B>0 and min(old,new)>=0 and 0<rho<=old+new)
        self.d=d
        self.gamma=old+new
        self.radius=(B/2+old)/self.gamma
        self.goal=min(B/2,self.gamma+old+rho)
        self.simple=self.goal==B/2
        self.e=e=rho/self.gamma
        self.step=e/2
        R=self.radius
        self.fine=fine=up_root(d*(d-1)/e)
        self.across=across=ceil(R*fine)
        self.last=last=ceil((R+1)/self.step)
        self.together=d*(2*across+1)**(d-1)*(2*last+1)
        self.scale=scale=max(1,up_root((d-1)/e),up_root(9*R*R*(d-1)))
        self.origin=origin=up_root(R*R*d/self.step**2)
        self.Dperiod=Dperiod=up_root(16*d)+3
        self.Tperiod=Tperiod=ceil(Q(7*(d-1),3))+2
        self.separate=d*(2*scale+1)**(d-1)*(2*origin+1)*Dperiod*Tperiod**(d-1)
        self.space=1 if self.simple else self.together+self.separate
        self.bits=(self.space-1).bit_length()
        self.width=(self.bits+7)//8

    def normed(self,x):
        ok(len(x)==self.d)
        return tuple(number(q)/self.gamma for q in x)

    def write(self,a,b):
        x,y=map(self.normed,(a,b))
        ok(max(square(x),square(y))<=self.radius**2)
        if self.simple:
            return b""
        d=self.d
        c=[(u+v)/2 for u,v in zip(x,y)]
        diff=[(u-v)/2 for u,v in zip(x,y)]
        j=max(range(d),key=lambda i:abs(diff[i]))
        rest=[i for i in range(d) if i!=j]
        r2=square(diff)
        if diff[j]<0:
            diff=[-z for z in diff]
        slopes=[diff[i]/diff[j] if diff[j] else Q(0) for i in rest]
        word=Word()
        word.put(j,d)
        if r2<=(1+self.e/2)**2:
            last=c[j]
            for i,t in zip(rest,slopes):
                u=nearest(c[i]*self.fine)
                word.put(u+self.across,2*self.across+1)
                last-=t*(Q(u,self.fine)-c[i])
            word.put(nearest(last/self.step)+self.last,2*self.last+1)
            ok(word.count==self.together)
            index=word.value
        else:
            v=[Q(1)]*d
            for i,t in zip(rest,slopes):
                u=nearest(t*self.scale)
                word.put(u+self.scale,2*self.scale+1)
                v[i]=Q(u,self.scale)
            word.put(nearest(inner(c,v)/self.step)+self.origin,2*self.origin+1)
            word.put(nearest(2*inner(diff,v))%self.Dperiod,self.Dperiod)
            tc=tangent(c,v)
            for i in rest:
                word.put(nearest((d-1)*tc[i])%self.Tperiod,self.Tperiod)
            ok(word.count==self.separate)
            index=self.together+word.value
        return index.to_bytes(self.width,"little")

    def read(self,record,observation,details=False):
        ok(type(record) is bytes and len(record)==self.width)
        index=int.from_bytes(record,"little")
        ok(index<self.space)
        y=self.normed(observation)
        d=self.d
        if self.simple:
            result=(Q(0),)*d
            return (result,"ball") if details else result
        joined=index<self.together
        word=Word(index if joined else index-self.together)
        j=word.get(d)
        rest=[i for i in range(d) if i!=j]
        if joined:
            ans=[Q(0)]*d
            for i in rest:
                ans[i]=Q(word.get(2*self.across+1)-self.across,self.fine)
            ans[j]=(word.get(2*self.last+1)-self.last)*self.step
            case="lens"
        else:
            v=[Q(1)]*d
            for i in rest:
                v[i]=Q(word.get(2*self.scale+1)-self.scale,self.scale)
            b=(word.get(2*self.origin+1)-self.origin)*self.step
            t=inner(y,v)-b
            ok(t!=0)
            tag=word.get(self.Dperiod)
            dist=Q(unwrap(2*abs(t),tag,self.Dperiod),2)
            py=tangent(y,v)
            p=[Q(0)]*d
            for i in rest:
                tag=word.get(self.Tperiod)
                p[i]=Q(unwrap((d-1)*py[i],tag,self.Tperiod),d-1)
            p[j]=-inner(p,v)
            factor=(b-dist*(1 if t>0 else -1))/square(v)
            ans=[u+factor*z for u,z in zip(p,v)]
            case="plane"
        ok(word.value==0)
        result=tuple(z*self.gamma for z in ans)
        return (result,case) if details else result
