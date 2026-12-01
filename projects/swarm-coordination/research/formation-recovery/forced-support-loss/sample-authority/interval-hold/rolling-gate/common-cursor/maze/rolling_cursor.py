"""Interpret the unchanged common episode compiler at a new physical consumer."""
from dataclasses import dataclass,replace
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from episode import Cursor,Step,Reject,serialized,close,cells
import formation_rolling as r

@dataclass(frozen=True)
class World:
    lim:Q
    lease:object
    # The assessor carries the private history; it is not an observation.
    held:object
    phase:int=0
    work:int=0
    stopped:bool=False
    outcome:str='open'

class RollingPort:
    CUT=1
    def __init__(self,mode='full',rebind=Q(0)):
        assert mode in ('full','point','through-use')
        self.mode,self.rebind=mode,rebind
    def encoded(self,lim,term):
        if self.mode=='point':return term is not None
        if self.mode=='through-use':
            last=r.T-r.state(lim)+(1-r.V)**2/(2*lim)+r.R+self.rebind
            return term is not None and term>last
        return str(term)
    def menu(self,n):
        return ('observe',) if n==0 else ('run','brake')
    def view(self,s,plane):
        if s.phase==1:
            val=self.encoded(s.lim,s.lease)
            return ('measure',int(s.lim),val)
        assert s.phase==2
        # A verified controlled hold is not evidence that the survey finished.
        return ('verified',s.outcome)
    def transitions(self,s,action,plane):
        if s.phase==0:
            assert action=='observe'
            return (replace(s,phase=1),)
        assert s.phase==1
        base=r.T-r.state(s.lim)+(1-r.V)**2/(2*s.lim)+self.rebind
        # A projected received term is a lower guarantee, not its holder's
        # unseen state. Qualification requires the actual supplier contract.
        stop=r.state(s.lim)+r.V*r.V/(2*s.lim)<r.L
        if not stop:return ()
        if action=='run':
            if (s.lease is None or s.held is None or s.lease>s.held or
                s.lease<=base+r.R or r.END+base+r.f.BYTE_DELAY>r.DEADLINE):
                return ()
            outcome='survey-and-side'
        elif action=='brake':
            outcome='survey-owed-side-settled'
        else:raise AssertionError(action)
        # "done" in the old compiler means local effect obligation disposed.
        # The outcome label, not this local terminal bit, scores mission work.
        return (replace(s,phase=2,work=7,outcome=outcome),)

def install(port,force_ready=False):
    selectable=(None,r.source.SHORT,r.source.LONG)
    belief=frozenset(World(Q(a),observed,actual) for a,observed,actual in
        product((4,8),selectable,selectable) if observed is None or observed==actual)
    groups=cells(port,belief,'observe')
    tails={}
    if force_ready:
        assert port.mode=='point'
    for c in groups.values():
        allowed=all(port.transitions(w,'run','qualified') for w in c)
        if force_ready and all(x.lease for x in c):
            action='run' if any(w.lim==8 for w in c) else 'brake'
        else:
            action='run' if allowed else 'brake'
        end=frozenset(v for w in c for v in port.transitions(w,action,'qualified'))
        tails[c]={c:Step(1,action,()),end:Step(2,'done',())}
    def validate(k,cell,tail):
        assert k is port and all(w.phase==1 for w in cell)
    return close(port,belief,{belief:'observe'},1,tails,validate,
                 f'formation-rail/v1/dynamics-4-8/T15-8/closed-50/{port.mode}/use-shift={port.rebind}')

def dispatched(image,port,args,mutate=False):
    cur=Cursor.load(serialized(image.scope,image.nodes),image.digest)
    assert cur.action(0)=='observe'
    def decide(end,actual_x,v,lim):
        # Same calibrated local state check as the native replay.
        assert abs(actual_x-(r.state(lim)+v*r.DT/2))<Q(1,10**10) and v==r.V
        cur.cross(1,('measure',int(lim),port.encoded(lim,end)))
        answer=cur.action(1)
        assert answer in ('run','brake')
        if mutate:
            try:cur.cross(2,('verified','invented-completion'))
            except Reject:pass
            else:raise AssertionError('false completion advanced the cursor')
        return answer=='run'
    scored=r.exercise(decide,*args)
    result='survey-and-side' if scored[0] is not None else 'survey-owed-side-settled'
    # Verified native physical/host receipt, not the input dispatch answer.
    cur.cross(2,('verified',result))
    assert cur.action(2)=='done'
    return scored

if __name__=='__main__':
    r.f.plant_geometry()
    exact,project=RollingPort(),RollingPort('through-use')
    img,small=install(exact),install(project)
    try:install(RollingPort('point'),force_ready=True)
    except Reject:pass
    else:raise AssertionError('point readiness compiled across incompatible lease ends')
    # Also reject legitimate receipt types at the wrong cut and wrong image.
    p=serialized(img.scope,img.nodes)
    try:Cursor.load(p,img.digest[::-1])
    except Reject:pass
    else:raise AssertionError('mismatched image loaded')
    # A revised physical/use horizon invalidates a perfectly true earlier
    # projected approval without erasing the source's settled old result.
    changed=RollingPort('through-use',Q(1,64))
    revised=install(changed)
    assert project.encoded(Q(8),r.source.LONG) and not changed.encoded(Q(8),r.source.LONG)
    try:Cursor.load(serialized(small.scope,small.nodes),revised.digest)
    except Reject:pass
    else:raise AssertionError('old projected authority reused at a later use horizon')
    n=ok=0
    norm=product((r.source.SHORT,r.source.LONG),(Q(49,16),Q(25,8)),
                 ('current','lost','stale'),(Q(4),Q(8)))
    replay=((r.source.LONG,Q(25,8),'current',Q(i),True) for i in (4,8))
    for args in (*norm,*replay):
        a=dispatched(img,exact,args,True)
        b=r.exercise(r.exact_guard,*args)
        c=dispatched(small,project,args,True)
        assert a==b==c
        n+=1;ok+=a[0] is not None
    assert len(small.nodes)<len(img.nodes)
    print(n,ok,len(img.nodes),len(small.nodes),img.digest,small.digest)
    print('use-qualified lease projection keeps the same native work, unlike a point-ready flag')
    print('one checked image dispatches both native actuator bounds and all admitted lease views')
    print('a changed through-use horizon requires a different admitted image')
    print('point-ready quotient and fabricated completion rejected; direct guarded execution ties')
