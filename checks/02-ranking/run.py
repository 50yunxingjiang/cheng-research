"""Replay public add-only reference collection. Python standard library only."""
import re, string, json, hashlib
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from fractions import Fraction
from paired import view, summarize, STRATEGIES
HERE=Path(__file__).resolve().parent
DROP=str.maketrans('','',string.punctuation)
ARTICLES=re.compile(r'\b(a|an|the)\b')
@lru_cache(maxsize=100000)
def norm(s):
    return ' '.join(ARTICLES.sub(' ',s.lower().translate(DROP)).split())

def unambiguous(seq):
    r=dict(seq)
    if len(r)!=len(seq):raise ValueError('non-unique keys')
    return r
def load(k):
    content=(HERE/'raw'/(k+'.json')).read_bytes()
    assert hashlib.sha256(content).hexdigest()==json.loads((HERE/'sources.json').read_bytes())[k]['sha256']
    return json.loads(content,object_pairs_hook=unambiguous)

def read_all():
    models={k:load(k) for k in ['BERT','BiDAF','nlnet']}
    data=load('dev');assert data['version']=='v2.0'
    rows={}
    for ai,article in enumerate(data['data']):
        for para in article['paragraphs']:
            for q in para['qas']:
                key=q['id']
                assert key not in rows
                refs=[norm(t['text']) for t in q['answers'] if norm(t['text'])]
                plausible=[norm(t['text']) for t in q.get('plausible_answers',[]) if norm(t['text'])]
                dataq=dict(article=ai+1,qid=key,can_add=bool(refs),impossible=q['is_impossible'],
                    refs=refs or [''],near=plausible,model={name:norm(m[key]) for name,m in models.items()})
                rows[key]=dataq
    assert all(set(rows)==set(m) for m in models.values())
    return list(rows.values()),list(models)
def calc(rows,ab,index):
    a,b=ab;pred=[];cert={}
    for q in rows:
        u=q['model'][a];v=q['model'][b]
        pred.append(view(q['qid'],u,v,{q['refs'][index]},q['can_add']))
        cert[q['qid']]=int(u in q['refs'])-int(v in q['refs'])
    return summarize(pred,cert)
def comparison(rows,names,index,individual):
    result={}
    for pair in combinations(names,2):
        a,b=pair
        g=calc(rows,pair,index)
        assert g['initial'][1]==individual[a]['initial']-individual[b]['initial']
        assert g['target']==individual[a]['complete']-individual[b]['complete']
        result[a+'--'+b]=g
    return result
def counts(rows,names,index):
    return {m:dict(initial=sum(q['model'][m]==q['refs'][index] for q in rows),
                   complete=sum(q['model'][m] in q['refs'] for q in rows),
                   mislabeled=sum(q['model'][m] in (q['near'] if q['impossible'] and q['near'] else q['refs']) for q in rows),
                   recognized_impossible=sum(q['model'][m]=='' and q['impossible'] for q in rows),
                   decoy_matched=sum(q['model'][m] in q['near'] and q['impossible'] for q in rows))
            for m in names}
def summary(pairs):
    obs=list(pairs.values());n=sum(q['n'] for q in obs)
    sum_counts={k:sum(q['queries'][k] for q in obs) for k in STRATEGIES}
    avg=sum(Fraction(q['fraction']) for q in obs)
    return dict(n=len(obs),informative=n,certified0=sum(q['queries']['hybrid']==0 for q in obs),
        changes=sum(q['changed'] for q in obs),ties=sum(q['target']==0 for q in obs),
        first_behind=sum(q['initial'][1]*q['target']<0 for q in obs),
        steps=sum_counts,uniform=float(avg),mincost=sum(q['best'] for q in obs),
        worst=sum(q['worst'] for q in obs),prefixes=sum(q['prefixes'] for q in obs),
        versus_uniform={s:[sum(q['queries'][s]*1< Fraction(q['fraction']) for q in obs),
                          sum(q['queries'][s]==Fraction(q['fraction']) for q in obs),
                          sum(q['queries'][s]>Fraction(q['fraction']) for q in obs)] for s in STRATEGIES},
        uniformDelta=float(1-sum_counts['hybrid']/avg) if avg else None,
        challengerDelta=1-sum_counts['hybrid']/sum_counts['challenger'] if sum_counts['challenger'] else None)

def analyze(rows,names,index):
    scores=counts(rows,names,index)
    pairs=comparison(rows,names,index,scores)
    article=defaultdict(list)
    for q in rows: article[q['article']].append(q)
    small={str(a)+':'+k:v for a,sub in article.items() for k,v in comparison(sub,names,index,counts(sub,names,index)).items()}
    whole=summary(pairs)
    qualifies={k:bool(p['n']) and 100*max(p['queries'][s] for s in ('original','hybrid'))<=85*p['n'] for k,p in pairs.items()}
    passes=sum(qualifies.values())>=2
    use=all(d['queries']['hybrid']<Fraction(d['fraction']) for d in pairs.values()) and (
         100*whole['steps']['hybrid']<=95*sum(Fraction(d['fraction']) for d in pairs.values()) and
         100*whole['steps']['hybrid']<=98*whole['steps']['challenger'] and whole['steps']['challenger']>0)
    return dict(scores=scores,pairs=pairs,whole=whole,small=small,article=summary(small),
                cost_by_pair=qualifies,eligible=passes,prefer_hybrid=use)
def output(name,data):
    content=(json.dumps(data,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode('utf-8')
    f=HERE/name
    if f.exists(): assert f.read_bytes()==content, name
    else:
        with f.open('xb') as out:out.write(content)
    print(name,len(content),hashlib.sha256(content).hexdigest())
def main():
    rows,names=read_all()
    report=dict(questions=len(rows),articles=len({q['article'] for q in rows}),open=sum(q['can_add'] for q in rows),
        single=sum(q['can_add'] and len(set(q['refs']))==1 for q in rows),
        closed=sum(q['impossible'] for q in rows),exception=sum(not q['can_add'] and not q['impossible'] for q in rows),
        near=sum(bool(q['near']) and q['impossible'] for q in rows))
    print(report,flush=True)
    for name,index in [('first',0),('last',-1)]:
        m=analyze(rows,names,index);report[name]=m
        print(name,m['scores'],m['whole'],m['article'],m['cost_by_pair'],m['prefer_hybrid'],flush=True)
        for k,r in m['pairs'].items():
            print(k,r['initial'],r['target'],r['n'],r['queries'],r['uniform'],r['best'],r['worst'],flush=True)
    output('verification.json',report)
if __name__=='__main__':main()
