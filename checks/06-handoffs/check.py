"""Recompute the seven displayed handoff tables from anonymous outcome records."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import json
def read(name):return json.loads(Path(__file__).with_name(name+'.json').read_bytes())
def sums(records,cols):return [sum(r[i]for r in records)for i in cols]
if not __debug__:raise RuntimeError('Keep assertions enabled')
a=read('known');b=read('versions')
assert len(a)==len(b)==288
for state in ('valid','missing','outdated'):
    for complete in (0,1):
        t=[r for r in a if r[1]==state and r[2]==complete]
        assert len(t)==48
        assert sums(t,[4,5])==([48,0]if complete or state=='valid'else[0,48]if state=='outdated'else[0,0])
        assert sum(r[3] for r in t)/48==(13.625 if complete else 9.3125)
for msg in ('explicit','operation','version'):
    for changed in (0,1):
        t=[r for r in b if r[0]==msg and r[1]==changed]
        assert len(t)==48
        total=sums(t,[3,4,5])
        assert total==([48,0,0] if msg=='explicit' or not changed else [0,48,0]if msg=='operation'else[0,0,48])
    print(msg,'mean length',sum(r[2]for r in b if r[0]==msg)/96)
v=read('transfer')
assert len(v)==128
for arm,retrieved,met,chars in [(0,25,57,1307),(1,28,60,1354)]:
    data=[r for r in v if r[0]==arm]
    assert len(data)==64 and sums(data,range(2,13))==[32,32,retrieved,met,met,met,met,met,64-met,0,chars]
    assert all(r[5] or not r[9] for r in data)
assert sum(not x[9] and x[2] and not x[4]for x in v)==11
diff=[sum((2*r[0]-1)*r[9]for r in v if r[1]==block)for block in range(1,9)]
assert sum(diff)==3
p=Fraction(sum(abs(sum(x*y for x,y in zip(diff,s)))>=abs(sum(diff)) for s in product((-1,1),repeat=8)),256)
assert p==Fraction(1,4)
print('batch differences',diff,'two-sided p',p)
for arm,want in [('original',[12,20,16,4]),('modified',[24,32,8,0]),('oracle',[32,40,0,0])]:
    t=[r for r in read('retrieval')if r[1]==arm]
    assert len(t)==40 and sum(x[2] for x in t)==32
    assert [sum(x[3]for x in t if x[2]),sum(x[4]for x in t),sum(x[5]for x in t if x[2]),sum(x[6]for x in t)]==want
for k,want in enumerate(([6,25,42,31,35,8166],[4,22,40,25,43,8213],[72,36,108,0,0,24183])):
    t=[r for r in read('updates')if r[0]==k]
    assert len(t)==108
    stat=[sum(r[2]for r in t if r[1]==i)for i in (1,0)]+sums(t,range(3,7))
    assert stat==want
eq=read('equivalence')
assert len(eq)==36
for col,want in enumerate(([36,0,0],[5,26,5],[4,28,4],[6,20,10],[0,0,36])):
    assert [sum(r[col]==i for r in eq)for i in [1,2,3]]==want
assert sums(eq,range(5))==[36,72,72,76,108]
d=read('disclosure')
assert len(d)==96
for block in range(1,7):
    for arm in ('story-label','story-scope','note-label','note-scope'):
        z=[r for r in d if r[0]==block and r[1]==arm]
        assert len(z)==4 and sums(z,[2,3,4])==[0 if arm=='story-scope'else 4,4,0]
print('Six blocks, directional agreement for the interaction. Sign test', Fraction(2,2**6))
print('All seven tables checked.')
