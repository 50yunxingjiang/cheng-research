"""An exact ambiguity for the first four of the five certified orientations."""
from math import gcd
from fractions import Fraction as F
from itertools import product
import json
from panel import FRAMES, LABELS, dot, cross, rot, norm, alt

def primitive(a):
    b=gcd(*a)
    return tuple(z//b for z in a)
def probe(u,y,i):return F(dot(u,y)**2,3*norm(u)*norm(FRAMES[i])**2)
def pair():
    R=list(map(rot,FRAMES))
    triples=0;choices=[]
    for l,m,t,a,b in product(range(4),repeat=5):
        if a==b:continue
        plus=R[3][a];minus=R[3][b]
        p=primitive(cross(R[0][l],R[1][m]))
        q=primitive(cross(p,R[2][t]))
        assert dot(q,p)==0
        r=dot(alt(plus,minus,1),p);s=dot(alt(plus,minus,-1),q)
        if not r*s:continue
        x=tuple(r*v-s*w for v,w in zip(q,p))
        y=tuple(r*v+s*w for v,w in zip(q,p))
        den=gcd(*x,*y);x=tuple(z//den for z in x);y=tuple(z//den for z in y)
        assert norm(x)==norm(y)and any(cross(x,y))
        A=[l,m,t,a];B=[l,m,t,b]
        z=[probe(x,R[i][h],i)for i,h in enumerate(A)]
        assert z==[probe(y,R[i][h],i)for i,h in enumerate(B)]
        u=[probe(x,j,4)for j in R[4]]
        v=[probe(y,j,4)for j in R[4]]
        delta=min(abs(h-k)for h in u for k in v)
        assert delta>0
        cosine=F(abs(dot(x,y)),norm(x))
        triples+=1
        if cosine<F(2,3)and delta>F(1,50):
            choices.append((norm(x),x,y,A,B,z,cosine,delta,u,v))
    N,x,y,A,B,z,c,d,u,v=min(choices)
    convert=lambda vals:[str(t)for t in vals]
    return dict(checked=triples,eligible=len(choices),norm2=N,left=x,right=y,labels=LABELS,
            left_index=A,right_index=B,first_four=convert(z),cosine=str(c),
            fifth_left=convert(u),fifth_right=convert(v),gap=str(d))
if __name__=='__main__':print(json.dumps(pair(),indent=1))
