"""Exact existing actuator and native transition, now guarded at each issue."""
from pathlib import Path
from tempfile import TemporaryDirectory
from dataclasses import dataclass
from contextlib import contextmanager
from itertools import product
from subprocess import run
import fcntl,json,sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'pinned'))
from native import CAP,start,view,transitions
from catalogue import Catalogue,Context
from coordinator import plant,open_db
from plant import connect
from brake import step as native_step
from causal_port import CausalPort
from future_cover import JointCover

def projection(v):
    if v[0]==2:return (v[0],v[1],None,v[3])
    return v

@dataclass(frozen=True)
class Live:
    catalogue: object
    belief: frozenset
    view: tuple
    schema: str
    effect_stamp: tuple
    law: str='fixed-964-transition'
    def pure_projection(self,prior):
        return projection if self.law==prior.law and (prior.schema,self.schema)==('timely','late') else None

class Actuator:
    def __init__(self,folder,crash=False,horizon=4):
        self.p=folder/'plant';self.j=folder/'coord';self.side=folder/'aux'
        self.lock=folder/'port'
        assert plant(self.p,'start')==plant(self.side,'start','side')=='ready'
        with connect(self.p) as d:d.execute('update plant set p=2,f=2')
        assert plant(self.p,'replace',1,2)=='replaced'
        self.horizon=horizon
        self.crash=crash
        self.uncovered_future=False
        self.schema='timely'
        self.possible=start(False)
        self.paid=False
        self.refused=[]
    @contextmanager
    def effect_boundary(self):
        with self.lock.open('a') as f:
            fcntl.flock(f,fcntl.LOCK_EX)
            try:yield
            finally:fcntl.flock(f,fcntl.LOCK_UN)
    def change(self,mask,mode):
        with self.effect_boundary():
            _,gen,_=plant(self.p,'lease')
            assert plant(self.p,'replace',gen+1,mask)=='replaced'
            self.schema=mode
    def read_side(self):
        if not self.paid:
            assert plant(self.side,'apply',0,0,1,0,'direct')==[0,0,-1,1]
            self.paid=True
    def context(self,cut):
        slot,gen,p,f=plant(self.p,'observe')
        slot2,gen2,mask=plant(self.p,'lease')
        assert (slot,gen,cut-1)==(slot2,gen2,slot)
        # Only authorized context observations enter the epistemic view.
        # Current owner still checks actual grant separately at issue.
        key=(cut,(p,f),None if self.schema=='late' and cut==2 else mask,self.paid)
        b=frozenset(s for s in self.possible if view(s,self.schema)==key)
        native=Catalogue(Context('primitive-brake-transfer-964',self.schema,'declared',self.horizon))
        names=('registered-source-law', 'unwarranted-future') if self.uncovered_future else ('registered-source-law',)
        cover=JointCover(names,{'registered-source-law':native})
        return Live(cover,b,key,self.schema,(slot,gen))
    def step(self,cut,a,crash,stamp):
        # The actual effect owner rejects stale captured stamps. Never
        # refresh the stamp independently of the policy certificate.
        slot,epoch=stamp
        assert slot==cut-1 and a in (-1,0,1)
        rr=run([sys.executable,'-B',str(ROOT/'pinned'/'coordinator.py'),str(self.j),str(self.p),str(slot),str(epoch),str(a),'0','direct',str(int(crash))],
               capture_output=True,text=True)
        assert rr.returncode==(73 if crash else 0),(rr.stderr,rr.stdout)
        # The actual actuator observes its slot even if the coordinator exits
        # after applying the action but before making its reply durable.
        assert plant(self.p,'observe')[:2]==[slot+1,epoch]
        if not crash:assert json.loads(rr.stdout)!=['denied']
    def execute_one(self,ctx,a,cut):
        self.step(cut,a,self.crash and cut==1,ctx.effect_stamp)
        if cut==2:self.read_side()
        self.possible=frozenset(n for s in ctx.belief for n in transitions(s,a,'declared'))
        assert self.possible
        return True
    def independent(self,ctx,cut):
        # Protected side duty is separate; refusal is recorded and not
        # reinterpreted as mission settlement. Only declared idle permitted.
        self.refused.append((cut,ctx.view))
        if cut>=2:self.read_side()
        return None
    def keep_clock_moving(self,cut):
        # Off-policy modeled evolution, not a new root admitted by port.
        # The pinned source needs an explicit idle tick to advance time.
        with self.effect_boundary():
            slot,gen,_=plant(self.p,'lease')
            self.step(cut,0,False,(slot,gen))
            self.possible=frozenset(n for s in self.possible for n in transitions(s,0,'declared'))

def scenario(folder,grip,mode,crash,change_again):
    s=Actuator(folder,crash)
    port=CausalPort(s)
    executed,_,_=port.run(None,1)
    assert executed is not None and executed.action==1
    with open_db(s.j) as book:
        assert book.execute('select count(*) from replies').fetchone()[0]==int(not crash)
    s.change(grip,mode)
    # The old stamp cannot be retried across this amendment.
    assert plant(s.p,'apply',1,executed.context.effect_stamp[1],1,0,'direct')==['denied']
    next_step,_,reason=port.run(executed,2)
    if mode=='late':
        assert next_step is None and reason==('view-change-invalidates-branches',)
    else:
        assert reason is None and next_step.action==(-1 if grip==1 else 1)
    if next_step is None:s.keep_clock_moving(2)
    # Another fault can take effect between commands: the actual grant
    # now fails the native continuation model rather than being locked out.
    s.change((grip if change_again else 3),mode)
    tail,_,reason3=port.run(next_step,3)
    if change_again:assert tail is None and reason3==('no-current-source-cover',)
    if tail is None:s.keep_clock_moving(3)
    s.change(3,mode)
    end,_,_=port.run(tail,4)
    if end is None:s.keep_clock_moving(4)
    truth,events=plant(s.p,'evaluate')
    zero=truth[:2]==[0,0]
    assert zero==(mode=='timely' and not change_again)
    assert len(events)==4 and s.paid and plant(s.side,'observe')[2:]==[0,0]
    assert all(e[3]==0 for e in events)
    # A closed port does not halt physics. Record actual containment
    # separately from service, and do not assert unqualified clearance.
    x=(2,2,0)
    gaps=[]
    for slot,gen,action,erased in events:
        x=native_step(x,action,bool(erased),True)
        gaps.append(x[2])
    assert tuple(truth[:3])==x
    gap_safe=max(map(abs,gaps))<=CAP
    assert gap_safe or (mode=='timely' and grip==2 and change_again)
    if zero:assert gap_safe
    return [grip,mode,crash,change_again,zero,gaps,gap_safe,[e[2] for e in events],list(reason or ()),list(reason3 or ())]


def announced_gap(folder):
    s=Actuator(folder)
    # The adapter has announced an additional possible context whose future
    # service/containment certificate is missing, before the first action.
    # There is no claim the core inferred it from the active world.
    s.uncovered_future=True
    port=CausalPort(s)
    for cut in range(1,5):
        ev,_,_=port.run(None,cut)
        assert ev is None
        s.keep_clock_moving(cut)
    truth,rows=plant(s.p,'evaluate')
    assert all(r[2]==0 for r in rows) and abs(truth[2])<=CAP and s.paid
    return {'missing_cover_blocked_commit':True,'actual_gap':truth[2],
            'main_not_settled':truth[:2]!=[0,0],'independent_paid':s.paid}

if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        out=[]
        for i,p in enumerate(product((1,2),('timely','late'),(False,True),(False,True))):
            d=Path(tmp)/str(i);d.mkdir()
            out.append(scenario(d,*p))
        missing=Path(tmp)/'announced';missing.mkdir()
        print(json.dumps({'traces':out,'announced_gap':announced_gap(missing)},sort_keys=True))
