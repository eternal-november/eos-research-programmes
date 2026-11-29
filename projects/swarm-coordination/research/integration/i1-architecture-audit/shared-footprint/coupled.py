"""The #959 policy admits real source-native multi-duty continuations."""
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sys
from source import plant, OLD, SIDE, GOALS
from stack import Duty,Proof,Outcome,recover,select,reference
DEAD={'none':0,'before':51,'after':52}
ORDERS={
 'old-first':(('old',3),('side',4),('side',5),('retry',6)),
 'side-first':(('side',3),('side',4),('old',5),('retry',6)),
}
CASES=('none','before','after')
def invoke(path,op,t,*args,crash='none'):
    r=run([sys.executable,'-B',str(Path(__file__).resolve().with_name('source.py')),
           str(path),op,str(t),*map(str,args)],capture_output=True,text=True)
    assert r.returncode==DEAD[crash],(op,args,r.stderr)
    return json.loads(r.stdout) if r.stdout else None
def prospect(view,order,had,fail,deadline):
    ((_,worker),snapshot)=view
    # May be concealed by the lost worker reply. Preserve both possible
    # histories; use native current geometry, not evaluator journal state.
    w=plant.from_view(snapshot)
    done=3 if had else None
    side=None
    for name,t in order:
        if name=='side':
            res=plant.step(w,SIDE)
            if res[2:]==(3,3):side=t
        elif done is None and t<=deadline:
            if name=='old' and fail=='before':continue
            result=plant.step(w,worker)
            if result[2:]==GOALS[worker]:
                done=(6 if name=='old' and fail=='after' else t)
    return Outcome(done if done else 6,True,side,
                   Proof(OLD,'exact',('source-keyed-owner',)) if done else None)

class Adapter:
    side_at=None
    def __init__(self,db,fail,deadline):
        self.db,self.fail,self.deadline=db,fail,deadline
        self.chosen=None
    def observe(self):return None
    def offers(self,duty,t):
        assert t==3
        view=invoke(self.db,'view',t)
        self.grant=tuple(view[0])
        return {label:[prospect(view,order,old,f,self.deadline)
                       for old,f in product((False,True),CASES)]
                for label,order in ORDERS.items()}
    def apply(self,label,cut):
        self.chosen=label
        evidence=None
        for name,t in ORDERS[label]:
            if name=='side':
                raw=invoke(self.db,'side',t)
                if raw[0]=='moved' and raw[1][2:]==[3,3]:self.side_at=t
            elif t<=self.deadline:
                fail=self.fail if name=='old' else 'none'
                # Invoke configured crash on a pending transaction only;
                # a known completed result needs no duplicate attempt.
                reply=invoke(self.db,'old',t,*self.grant,fail,crash=fail)
                if reply:
                    assert t <= self.deadline
                    assert reply[0] in ('applied','historical')
                    evidence=Proof(OLD,'exact',tuple(reply[1]))
        return evidence
def one(path,prior,fault,fail,op,limit=6):
    invoke(path,'init',-1)
    if prior:invoke(path,'old',0,0,0,'after',crash='after')
    else:invoke(path,'ambient',0,crash='after')
    invoke(path,'switch',1)
    oldview=invoke(path,'view',1)
    if fault:invoke(path,'switch',2)
    a=Adapter(path,'none' if prior else fail,limit)
    d=Duty(OLD,'exact',limit)
    res=recover(a,d,5,(3,),op)
    if a.chosen is None:
        # The independent side duty has its own qualified path even when
        # the joint positive service predicate has become unprovable.
        for t in (3,4):assert invoke(path,'side',t)[0]=='moved'
    got=invoke(path,'read',6)
    assert got['side'][1][2:]==[3,3] and got['side'][0]<=5
    if limit==6:
        assert a.chosen==('side-first' if fault else 'old-first')
        assert res[0]=='settled' and list(res[1].witness)==got[OLD][1]
        if prior:assert got[OLD][0]==0 and got[OLD][1][1:]==[0,2,1]
        else:assert got[OLD][1][1]==(2 if fault else 1)
    else:
        assert a.chosen is None and res==('unresolved',None) and OLD not in got
    return a.chosen,oldview,got,res
def main():
    paired={}
    for prior,fault,fail in product((False,True),(False,True),CASES):
        with TemporaryDirectory() as tmp:
            p=Path(tmp)
            r=one(p/'core',prior,fault,fail,select)
            assert r==one(p/'reference',prior,fault,fail,reference)
            if not prior:paired[fault,fail]=r[1]
            else:assert paired.pop((fault,fail))==r[1]
    assert not paired
    with TemporaryDirectory() as tmp:
        p=Path(tmp)
        one(p/'tight',False,True,'before',select,5)
    with TemporaryDirectory() as tmp:
        p=Path(tmp)/'bad-order'
        invoke(p,'init',-1)
        invoke(p,'ambient',0,crash='after')
        invoke(p,'switch',1)
        invoke(p,'switch',2)
        g=invoke(p,'view',3)[0]
        assert g==[2,2]
        assert invoke(p,'old',3,*g,'none')[0]=='applied'
        assert invoke(p,'side',4)==invoke(p,'side',5)==['blocked']
        got=invoke(p,'read',6)
        assert OLD in got and 'side' not in got
        print('Matched unchanged old-first execution settles its own key and blocks both native side attempts')
    print('12 matched source histories: all old and side duties settle; second fault makes side-first necessary')
    print('Deadline shortened by one slot: joint claim withheld, side still completes')
if __name__=='__main__':main()
