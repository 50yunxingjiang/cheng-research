"""Finite counts for lag-b exclusion. Pure Python. No network, no Monte Carlo."""
from pathlib import Path
from collections import defaultdict
from itertools import product,permutations
from fractions import Fraction as F
import math,json
def trial(N,b,T,H,mod,tag):
    # True law on active forbidden queue, anchor values and state.
    def advance(z,y,t):return (3*z+y+tag*(z+1)*(y+1)+(t%3)*y*y)%mod
    qden=N**T
    zero=((0,),0)
    raw={((),*zero):1}
    Q={0:1}
    reps={zero:F(1)}
    moments={zero:F(1)}
    den=1; rows=0
    for t in range(T):
        k=min(t,b)
        law=defaultdict(int);pool=defaultdict(lambda:[0]*N);nxt=defaultdict(int)
        qnext=defaultdict(int)
        for (queue,A,z),mass in raw.items():
            law[A,z]+=mass
            for i in range(N):
                if i in queue:continue
                pool[A,z][i]+=mass
                v=advance(z,i,t)
                anchors=A+(v,) if (t+1)%H==0 else A
                nxt[(queue+(i,))[-b:],anchors,v]+=mass
        for u,m in Q.items():
            for y in range(N):qnext[advance(u,y,t)]+=m
        assert sum(law.values())==den
        assert {x:F(y,den)for x,y in law.items()}==reps
        rep2=defaultdict(F);mom2=defaultdict(F)
        for (A,z),p in reps.items():
            hits=pool[A,z]
            assert sum(hits)==law[A,z]*(N-k)
            rows+=1
            for i,count in enumerate(hits):
                if not count:continue
                prob=F(count,law[A,z]*(N-k))
                v=advance(z,i,t)
                anchors=A+(v,) if (t+1)%H==0 else A
                rep2[anchors,v]+=p*prob
                mom2[anchors,v]+=moments[A,z]*prob**2*N
        den*=N-k;raw=nxt;reps=rep2;moments=mom2;Q=qnext
    end=defaultdict(F);orig=defaultdict(F)
    for (A,z),x in reps.items():end[z]+=x
    for (_,A,z),x in raw.items():orig[z]+=F(x,den)
    assert end==orig and sum(end.values())==1 and sum(Q.values())==qden
    terminal=sum(v*v*qden/Q[z]for z,v in end.items())
    moment=sum(moments.values())
    assert 1<=terminal<=moment<=F(qden,den)
    return dict(n=N,b=b,t=T,H=H,width=mod,tag=tag,contexts=rows,terminal=math.log(terminal),
                regenerated=math.log(moment),full=math.log(qden/den))
def groups():
    stats=[]
    for n,b,t in [(5,1,8),(6,2,9),(7,2,11),(9,3,10)]:
        for h in (b+1,2*b+1,t):
            for task in (0,1,2):stats.append(trial(n,b,t,h,2+task%2,task))
    return stats
def lg_loss(Fn,T):
    # Bounds on -log((F)_T/F^T). First three powers and nonnegative tail.
    m=T-1
    lo=F(T*m,2*Fn)+F(m*T*(2*T-1),12*Fn**2)+F(T*T*m*m,12*Fn**3)
    tail=F(T*m**4,4*Fn**3*(Fn-m))
    return float(lo),float(lo+tail)
def counter(e):
    n=2**e
    T=n*n; N=T*T; G=n*T
    low,high=lg_loss(N,T);a,b=lg_loss(G,T)
    sl=n*math.log(n)
    # Favorable event: all bucket labels are distinct.
    witness=low+(low-b)/sl
    # Stirling bounds on ln choose(G,T), plus at most ln 2 for the extra state.
    logfact=(T+.5)*math.log(T)-T+.5*math.log(2*math.pi)
    logw_hi=T*math.log(G)-logfact-a+math.log(2)
    logw_lo=T*math.log(G)-logfact-1/(12*T)-b
    def mu(w,L):
        v=min(T,w/L)
        # Integral divided by N. The exact sum differs by at most T/N.
        return v/T*(1-.5*v/T)
    L=math.log(T)
    return dict(exponent=e,full=[low,high],witness_lower=witness,nominal=[mu(logw_lo,L)-1/T,mu(logw_hi,L)],
                scaled=[mu(logw_lo,L-math.log1p(sl))-1/T,mu(logw_hi,L-math.log1p(sl))])
if __name__=='__main__':
    samples=groups()
    examples=[counter(e)for e in [4,8,16,32,64,128,256]]
    assert examples[-1]['witness_lower']>.49 and examples[-1]['nominal'][1]<.38
    out=dict(samples=samples,examples=examples)
    print('exact instances',len(samples),'state contexts',sum(s['contexts'] for s in samples))
    print('Rounding to floating point only in displayed logs and scaled values.')
    for e in examples:print(e['exponent'],e['witness_lower'],e['nominal'][1],e['scaled'][0])
    f=Path(__file__).with_name('lag-law.json')
    if f.exists():assert out==json.loads(f.read_bytes())
    else:f.write_text(json.dumps(out,indent=1)+'\n',encoding='utf8')
