"""Replay frozen public score tables through the offline calculator.

This verifier reconstructs anonymous exact-match inputs from equality classes
and opening labels. It sends only those inputs and the checked prefix to
the calculator. Hidden final labels are read by the verifier, not the tool.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
import json, os, sys, random
from collections import Counter

HERE=Path(__file__).resolve().parent
PLUGIN=Path(os.environ.get('REVIEW_TEST_ROOT',HERE.parents[1]/'plugins/review-bounds')).resolve()
DATA=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE.parent/'02-ranking'
sys.path[:0]=[str(PLUGIN/'skills/review-bounds/scripts'),str(DATA)]
import rb_compare as rb
import reproduce as saved
import conditional

def value(i):
    return 'p'+str(i) if i else ''
def reconstruct(record,k,i,j,t):
    a,b=value(record[i+6]),value(record[j+6])
    row={'id':str(k),'left':a,'right':b}
    if not record[1]:
        row['mode']='abstain'
    else:
        refs=sorted({v for m,v in [(i,a),(j,b)] if saved.init(record,m,t)})
        row.update(mode='add',refs=refs or ['other'])
    return row

def verify(name,folder,t=2):
    labels,records=saved.file(name)
    result=Counter()
    probe=folder/'open.json'
    for i,j in combinations(range(len(labels)),2):
        opening=[reconstruct(x,k,i,j,t) for k,x in enumerate(records)]
        probe.write_text(json.dumps(opening,separators=(',',':')),encoding='utf-8')
        items,_=rb.parse_rows(probe,True)
        del opening
        v,d,_,reference=saved.evalrows(records,len(labels),i,j,t)
        actual=sum(d.values())
        assert len(items)==len(reference)
        for w,x in zip(items,reference):
            assert (w.key,w.same,w.initial,w.lower,w.upper)==(str(x.key),x.same,x.base,x.low,x.high)
            assert w.lower<=d[x.key]<=w.upper
        result['rows']+=len(items)
        result['pairs']+=1
        unresolved=[p.key for p in reference if p.low<p.high]
        order=[p.key for p in reference if not p.same]
        random.Random('check-v1-'+name+'-'+str(i)+'-'+str(j)).shuffle(order)
        at_start=rb.compare_core(items,{},0,next_count=len(items))
        result['needed_support']+=int(not at_start['can_stop_for_objective'])
        result['variable_rows']+=len(unresolved)
        if not at_start['can_stop_for_objective']:
            ids=list(map(int,at_start['next_ids']))
            assert sorted(ids)==unresolved
        else:
            assert not at_start['next_ids']
            ids=unresolved
        # Independently accumulate endpoints in queue order for every prefix.
        lo=sum(x.low for x in reference);hi=sum(x.high for x in reference)
        initial=(lo,hi)
        first=None
        for count,k in enumerate([None]+ids):
            if k is not None:
                lo+=d[k]-reference[k].low;hi+=d[k]-reference[k].high
            assert lo<=actual<=hi
            result['prefixes']+=1
            if first is None and (lo>0 or hi<0 or lo==hi==0):first=count
        assert lo==hi==actual and first is not None
        if name=='development' and t==2:
            print(labels[i],labels[j],list(initial),'complete',actual,'first',first,flush=True)
        # Exercise exact decisions, including the first conclusive step and its predecessor.
        points=[(ids,0,0,None),(ids,max(0,first-1),0,None),(ids,first,0,None),
                (ids,len(ids),0,None),(order,len(order)//3,0,2),
                (order,len(order)//2,3,1),(order,len(order),1,None)]
        for seq,end,budget,lead in points:
            checked={k:d[k] for k in seq[:end]}
            want=conditional.static_bound(reference,checked,budget)
            output=rb.compare_core(items,{str(k):z for k,z in checked.items()},budget,lead)
            left,right=output['interval']
            assert [left,right]==want and left<=actual<=right
            key='left' if left>0 else 'right' if right<0 else 'tie' if left==right==0 else 'unresolved'
            if lead is not None:
                key='yes' if left>=lead else 'no' if right<lead else 'unresolved'
            assert output['decision']==key and output['can_stop_for_objective']==(key!='unresolved')
            assert not {int(s) for s in output['next_ids']}.intersection(checked)
            if output['can_stop_for_objective']:assert not output['next_ids']
            if budget==0 and lead is None:
                assert output['can_stop_for_objective']==(end>=first)
            result['calculator_checks']+=1
        # Check that throwing away all initial labels widens to the hard range.
        unknown=[rb.Item(z.key,z.same,-int(not z.same),int(not z.same),0,'unknown') for z in items]
        q=rb.compare_core(unknown,{})
        assert q['interval']==[-len(order),len(order)] and abs(actual)<=len(order)
        result['calculator_checks']+=1
    print(name,'column',t,dict(result),flush=True)
    return result

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required. Run without -O.')
    with TemporaryDirectory(prefix='public-review-') as work:
        totals=Counter()
        for a in ['development',*saved.read('transfer')['groups']]:
            totals.update(verify(a,Path(work)))
        assert totals['pairs']==143
        print('Primary',json.dumps(dict(totals),sort_keys=True),flush=True)
        extras=verify('development',Path(work),3)
        print('Alternate opening',json.dumps(dict(extras),sort_keys=True))
