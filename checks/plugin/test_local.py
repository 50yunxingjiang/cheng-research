"""Test the installed script as a user and compare exact bounds to finite enumeration."""
from pathlib import Path
import sys,os,json,csv,shutil,subprocess,itertools,random,math
from fractions import Fraction as F
from tempfile import TemporaryDirectory
from collections import Counter
import unittest
ROOT=Path(__file__).resolve().parent
PLUGIN=Path(os.environ.get('REVIEW_TEST_ROOT',ROOT.parents[1]/'plugins'/'review-bounds')).resolve()
SKILL=PLUGIN/'skills/review-bounds'
sys.path.insert(0,str(SKILL/'scripts'))
from rb_common import Invalid,probability
import rb_fixed as fixed
import rb_compare as compare
import rb_sampling as sampling

def invoke(*args,success=True):
    cmd=[sys.executable,'-I','-B',str(SKILL/'scripts/review.py'),*map(str,args)]
    x=subprocess.run(cmd,capture_output=True,text=True,encoding='utf8',timeout=28,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
    assert x.returncode==(0 if success else 2),(x.stdout[:300],x.stderr[:300])
    return json.loads(x.stdout if success else x.stderr)
def dump(p,x):
    p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    return p
class Plans(unittest.TestCase):
    def test_hit(self):
        p=invoke('plan','--n',100,'--budget',50,'--faults',5,'--target','95%')
        self.assertEqual((p['max_priority'],p['evaluated_random'],p['uniform_minimum_for_hit_only']),(10,40,45))
        self.assertTrue(p['target_met'])
        self.assertLess(p['one_more_at_criterion']['percent'],95)
    def test_recognition(self):
        p=invoke('plan','--n',100,'--budget',50,'--faults',5,'--target','0.95','--sensitivity','.5')
        self.assertEqual([round(p['bounds'][k]['percent'],2) for k in ('hit','independent','conditional','marginal')],[95.18,71.86,47.59,32.57])
    def test_impossible(self):
        p=invoke('plan','--n',100,'--budget',44,'--faults',5,'--target','95%')
        self.assertFalse(p['target_met'])
        self.assertIsNone(p['max_priority'])
        self.assertEqual(p['uniform_minimum_for_hit_only'],45)
    def test_marginal_can_rise(self):
        self.assertEqual(sampling.rates(5,3,2,0,F(1,2))['marginal'],F(3,10))
        self.assertEqual(sampling.max_prefix(5,3,2,F(1,3),'marginal',F(1,2)),2)
    def test_fixed(self):
        p=invoke('plan','--n',100,'--budget',50,'--faults',5,'--target','.95','--priority',11)
        self.assertFalse(p['target_met'])
        self.assertFalse(p['optimized'])
    def test_edge(self):
        self.assertEqual(sampling.hit(5,5,3,5),1)
        self.assertEqual(sampling.min_uniform(49,7,F(1)),43)
        self.assertIsNone(sampling.max_prefix(1,0,1,F(1)))
        self.assertEqual(sampling.max_prefix(3,3,1,F(1)),3)
    def test_precise(self):
        self.assertEqual(probability('95%'),F(19,20))
        self.assertEqual(probability('0.9967'),F(9967,10000))
        for s in ['1e-4','-1','Inf','101%','95','0.95..','']:
            with self.assertRaises(Invalid):probability(s)
    def test_small(self):
        for n in range(1,10):
            for k in range(n+1):
                for m in range(1,n+1):
                    for r in [F(1,2),F(3,4),F(1)]:
                        values=[]
                        for t in range(k+1):
                            counts=Counter(sum(i>=n-m for i in (*range(t),*s))for s in itertools.combinations(range(t,n),k-t))
                            tot=sum(counts.values())
                            hit=1-F(counts[0],tot)
                            ind=1-sum(v*(1-r)**x for x,v in counts.items())/tot
                            ex=F(sum(v*x for x,v in counts.items()),tot)
                            mar=r if m>n-t else max([F(0)]+[(ex*r-F(sum(v*max(0,x-j)for x,v in counts.items()),tot))/j for j in range(1,m+1)])
                            ref=dict(hit=hit,independent=ind,conditional=r*hit,marginal=mar)
                            self.assertEqual(sampling.rates(n,k,m,t,r),ref);values.append(ref)
                        for key in ref:
                            goal=F(7,20)
                            opt=max((i for i,v in enumerate(values)if v[key]>=goal),default=None)
                            self.assertEqual(sampling.max_prefix(n,k,m,goal,key,r),opt)
    def test_receipt(self):
        with TemporaryDirectory()as dr:
            f=Path(dr)/'ranked.csv';f.write_text('id\n'+'\n'.join('a'+str(k) for k in range(100)),'utf8')
            d=Path(dr)/'result.json'
            cmd=('plan','--n',100,'--budget',50,'--faults',5,'--target','.95','--ids',f,'--out',d)
            invoke(*cmd)
            v=json.loads(d.read_bytes());keys=v['priority_ids']+v['random_ids']
            self.assertEqual(len(set(keys)),50)
            self.assertEqual(keys[:10],['a'+str(i)for i in range(10)])
            frozen=d.read_bytes()
            invoke(*cmd,success=False);self.assertEqual(frozen,d.read_bytes())
            f.write_text('id\na\na\n','utf8')
            invoke(*cmd[:-1],Path(dr)/'x.json',success=False)
            self.assertFalse((Path(dr)/'x.json').exists())
class Compare(unittest.TestCase):
    def test_docs(self):
        case=SKILL/'references/example.csv';labels=SKILL/'references/checked.csv'
        reference=('compare','--input',case)
        invoke(*reference,success=False)
        out=invoke(*reference,'--exceptions',0)
        self.assertEqual(out['interval'],[-2,1]);self.assertEqual(out['winner'],'unresolved')
        out=invoke(*reference,'--exceptions',0,'--checks',labels,'--min-lead',2)
        self.assertEqual((out['interval'],out['decision'],out['winner']),([1,1],'no','left'))
    def test_untrusted(self):
        with TemporaryDirectory()as dr:
            p=Path(dr)/'a.csv';p.write_text('id,left,right\na,u,u\nb,u,v\n','utf-8-sig')
            z=invoke('compare','--input',p)
            self.assertEqual(z['interval'],[-1,1]);self.assertEqual(z['next_ids'],['b'])
    def test_frontier(self):
        rows=[compare.Item(str(i),False,1,1,1,'fixed')for i in range(3)]
        self.assertEqual(compare.compare_core(rows,{},1)['interval'],[1,3])
        self.assertEqual(compare.compare_core(rows,{},2)['interval'],[-1,3])
        self.assertEqual(compare.compare_core(rows,{'1':-1},1)['interval'],[1,1])
        with self.assertRaises(Invalid):compare.compare_core(rows,{'1':-1},0)
    def test_bound_by_worlds(self):
        rng=random.Random(314)
        for trial in range(350):
            n=rng.randint(1,6)
            items=[]
            for j in range(n):
                x,y=sorted(rng.choices([-1,0,1],k=2))
                equal=rng.random()<.16
                if equal:x=y=0
                items.append(compare.Item(str(j),equal,x,y,rng.randint(x,y),'unknown' if (x,y)==(-1,1)else 'add'))
            target=rng.randint(1,n)
            cap=rng.randrange(n+1)
            world=list(itertools.product(*[([0]if t.same else [-1,0,1])for t in items]))
            checked={i.key:rng.choice([0]if i.same else [-1,0,1])for i in items if rng.random()<.25}
            valid=[sum(w)for w in world if all(checked.get(i.key,z)==z for i,z in zip(items,w)) and sum(not i.lower<=v<=i.upper for i,v in zip(items,w))<=cap]
            if not valid:
                with self.assertRaises(Invalid):compare.compare_core(items,checked,cap,target)
                continue
            lo=min(valid);hi=max(valid)
            res=compare.compare_core(items,checked,cap,target)
            self.assertEqual(res['interval'],[lo,hi])
            self.assertEqual(res['decision'],'yes' if lo>=target else 'no' if hi<target else 'unresolved')
            self.assertEqual(res['winner'],'left' if lo>0 else 'right' if hi<0 else 'tie' if hi==lo==0 else 'unresolved')
            self.assertFalse(set(res['next_ids'])&set(checked))
            self.assertEqual(bool(res['next_ids']),not res['can_stop_for_objective'])
    def test_malformed(self):
        with TemporaryDirectory()as d:
            p=Path(d)/'data.json'
            for bad in ['[{"id":"a","id":"b","left":"y","right":"z"}]', '[]','[{"id":"test","left":"a","right":"b","mode":"add"}]','[{"id":"a","left":null,"right":"none"}]','[{"id":"a","left":"a","right":"b","refs":["b"]}]']:
                p.write_text(bad,encoding='utf8')
                with self.assertRaises(Invalid):compare.parse_rows(p)
            p=Path(d)/'data.csv'
            for s in ['id,id,left,right\na,b,x,y\n','id,left,right\na,b\n','id,left,right\na,b,c\na,x,y','id,left,right\na,b,','id,left,right\na, b,c','id,left,right,bad\na,b,c,d']:
                p.write_text(s,encoding='utf8')
                with self.assertRaises(Invalid):compare.parse_rows(p)
    def test_json(self):
        with TemporaryDirectory()as d:
            p=dump(Path(d)/'data.json',[dict(id='灯',left='甲',right='乙',mode='add',refs=['甲','乙']),dict(id='S',left='',right='A',mode='abstain')])
            rec,_=compare.parse_rows(p,True)
            self.assertEqual(compare.compare_core(rec,{},0)['interval'],[1,1])
    def test_identical_mislabel(self):
        with TemporaryDirectory()as d:
            f=Path(d)/'data.csv';f.write_text('id,left,right\na,x,x\n','utf8')
            c=Path(d)/'checked.csv';c.write_text('id,delta\na,-1\n','utf8')
            invoke('compare','--input',f,'--checks',c,success=False)
class Fixed(unittest.TestCase):
    def test_all_small_populations(self):
        for n in range(1,9):
            for k in range(1,n+1):
                for pos in range(n+1):
                    for neg in range(n+1-pos):
                        truth=pos-neg
                        for rate in [F(1,100),F(1,5)]:
                            miss=0;count=0
                            for p in range(min(pos,k)+1):
                                for m in range(min(neg,k-p)+1):
                                    mass=math.comb(pos,p)*math.comb(neg,m)*math.comb(n-pos-neg,k-p-m)
                                    if not mass:continue
                                    count+=mass
                                    (lo,hi),(x,y)=fixed.range_at(n,k,p,m,rate)
                                    self.assertLessEqual(x,truth);self.assertLessEqual(truth,y)
                                    if not lo<=truth<=hi:miss+=mass
                            self.assertEqual(count,math.comb(n,k));self.assertLessEqual(F(miss,count),rate)
    def test_single_look_files(self):
        with TemporaryDirectory()as d:
            path=Path(d)
            f=path/'a.csv';f.write_text('id,left,right\nmatch,q,q\n'+''.join(f'u{i},x,y\n'for i in range(10)),encoding='utf8')
            plan=path/'draw.json';c=path/'scores.csv'
            first=invoke('draw','--input',f,'--size','7','--risk','1%','--out',plan)
            r=json.loads(plan.read_bytes());ids=r['ids']
            self.assertEqual(len(set(ids)),7);self.assertNotIn('match',ids)
            cmd=('estimate','--input',f,'--draw',plan,'--checks',c)
            def save(v):c.write_text('id,delta\n'+'\n'.join(x+',1'for x in v),encoding='utf8')
            save(ids[:-1]);invoke(*cmd,success=False)
            save(ids);z=invoke(*cmd)
            self.assertEqual(z['deterministic']['interval'],[4,10]);self.assertEqual(z['decision'],'left')
            r['size']=6;old=plan.read_bytes();dump(plan,r);invoke(*cmd,success=False);plan.write_bytes(old)
            f.write_bytes(f.read_bytes()+b'\n');invoke(*cmd,success=False)
    def test_full_and_empty(self):
        for n in range(1,8):
            for z in range(n+1):
                for p in range(n-z+1):
                    u,h=fixed.range_at(n,n,p,z,F(1,100))
                    self.assertEqual(u,[p-z,p-z]);self.assertEqual(u,h)
        with self.assertRaises(Invalid):fixed.range_at(20,0,0,0,F(1,100))
if __name__=='__main__':unittest.main(verbosity=2)
