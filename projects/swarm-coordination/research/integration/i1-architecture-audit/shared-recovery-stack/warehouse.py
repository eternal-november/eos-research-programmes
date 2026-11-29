"""Adapter of the externally runnable #955 warehouse worker/broker."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys,json
from itertools import product
from stack import *
from collections import Counter
src=Path(sys.argv[1]).resolve()
plant=Path(sys.argv[3]).resolve()
sys.path.insert(0,str(src))
from delivery import dispatch,TOKENS

def invoke(db,op,*args,expected=0):
    r=run([sys.executable,'-B',str(src/'worker.py'),str(plant),str(db),op,*map(str,args)],
          capture_output=True,text=True)
    assert r.returncode==expected,(op,args,r.stderr)
    return json.loads(r.stdout) if r.stdout else None

def settle(path,grant,t,crash='none',arm='core'):
    return invoke(path,'apply',*grant,t,crash,arm,expected={'none':0,'before':51,'after':52}[crash])

class Adapter:
    side_at=None
    def __init__(self,db,frames,crash,retry_reserved,arm):
        self.db,self.frames,self.crash,self.retry_reserved=db,frames,crash,retry_reserved
        self.arm=arm
        self.issued=[]
    def observe(self):
        # Historical data reaches this client through an explicit worker
        # reply, not via a free evaluator query to the underlying journal.
        return None
    def offers(self,duty,t):
        tag=self.frames[t]
        if tag not in TOKENS:return {}
        grant=TOKENS[tag]
        if grant!=tuple(invoke(self.db,'current')):return {}
        # Two alternatives survive the missing reply regardless of actual
        # old settlement: the native keyed owner either replays an
        # immutable receipt or publishes the effect and its result once.
        # The whole-run recovery grade includes one actual failure:
        # at t=5 a new receipt can still be paid at protected retry t=6.
        # Tight radio cutoff excludes the reserve; do not promise it.
        due = t if t==6 else 6
        can_retry=t==6 or self.retry_reserved
        projected=Proof('old-42','exact',('keyed-native-owner',))
        return {grant:[Outcome(t,True,self.side_at,projected),
                       Outcome(due,can_retry,self.side_at,projected)]}
    def apply(self,grant,t):
        # Same crash cut at first new effect as reference #955; if the
        # key already has a result the worker returns it before a crash.
        crash=self.crash if t==5 else 'none'
        self.issued.append((grant,t))
        value=settle(self.db,grant,t,crash,self.arm)
        if value is None:return None
        assert value[0] in ('historical','fresh')
        return Proof('old-42','exact',tuple(value[1]))

def test(base,prior,second,stale,crash,op,cap=8):
    # A small native setup entry uses pinned worker primitives. Scenario
    # selectors are evaluator-side and never given to stack.recover.
    import subprocess
    db=base/'warehouse.db'
    r=subprocess.run([sys.executable,'-B',str(Path(__file__).resolve().with_name('warehouse_eval.py')),str(plant),str(src),str(db),'init'],check=True)
    if prior:settle(db,(10,0,0),0,'after')
    else:invoke(db,'ambient',0,'exit',expected=52)
    invoke(db,'transition',11,1,1)
    frames=dispatch(second,stale,cap)
    assert frames[2]=='Q:s0' and (not second or frames[3]=='-')
    side=invoke(db,'ambient',3)
    if second=='late':
        held=tuple(invoke(db,'current'))
    if second:invoke(db,'transition',10,2,2)
    if second=='late':
        probe=settle(db,held,4)
        assert probe==(['historical',[1,0,2,1]] if prior else ['stale',None])
    if stale:
        stale_reply=settle(db,TOKENS[frames[4]],4)
        assert stale_reply==(['historical',[1,0,2,1]] if prior else ['stale',None])
    # A pending worker alone can crash at apply; a previous exact commit
    # is never regenerated from coordinates. Case crash is the injector.
    a=Adapter(db,frames,'none' if prior else crash,cap==8,'core' if op is select else 'direct')
    a.side_at=2 if side[2:]==[3,4] else None
    resolved=recover(a,Duty('old-42','exact',6),2,(5,6),op)
    d=json.loads(subprocess.check_output([sys.executable,'-B',str(Path(__file__).resolve().with_name('warehouse_eval.py')),str(plant),str(src),str(db),'read'],text=True))
    assert d['side']==3 and a.side_at==2
    if cap==8:
        assert resolved[0]=='settled' and list(resolved[1].witness)==d['result']
        if prior:assert d['result']==[1,0,2,1] and d['org']==[10,0,0,0]
        else:
            carrier=2 if second else 1
            assert d['org']==([10,2,2,6 if crash=='before' else 5] if second else [11,1,1,6 if crash=='before' else 5])
            assert d['result'][1:]==[carrier,2,carrier+1]
    else:
        assert resolved==('unresolved',None) and not a.issued and d['result'] is None
    return resolved,d,tuple(a.issued)

def main():
    # Include every declared recovery history; the separate direct
    # reference runs on a separate plant with the same inputs.
    c=Counter()
    for prior,second,stale,crash in product((False,True),(False,'early','late'),(False,True),('none','before','after')):
        with TemporaryDirectory() as d:
            p=Path(d);x=p/'a';y=p/'b';x.mkdir();y.mkdir()
            assert test(x,prior,second,stale,crash,select)==test(y,prior,second,stale,crash,reference)
            c['settled']+=1
            c['second_fault']+=bool(second)
    with TemporaryDirectory() as d:
        test(Path(d),False,'early',True,'before',select,6)
    print('warehouse',dict(c),'tight reserve correctly unresolved, side completes')
if __name__=='__main__':main()
