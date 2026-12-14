"""No reliance on any preliminary score. Every normalized disagreement is open."""
from stress import gather
from paired import View,summarize
from run import output
if __name__=='__main__':
    r,d,_,_=gather()
    t=summarize([View(b.key,b.base,b.low,b.high) for b in r],d)
    assert t['initial']==[-3020,0,3020] and t['target']==346
    output('unchecked.json',t)
