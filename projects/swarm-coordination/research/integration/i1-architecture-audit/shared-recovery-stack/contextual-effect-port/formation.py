"""Second installed adapter reuses the exact existing #959/#956 plant path."""
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import fcntl,sys,json

from warehouse import root,Row,delta
sys.argv[2:]=[str(root/'pinned'/'brake')]
from brakes import Adapter as PreviousAdapter,plant,issue,prefix,SUB,CAP
from stack import Duty,certifies
from runtime import export,ContextualPort

CUT=2
REQUIRED=frozenset((SUB,'side'))
HISTORIES=(-1,0,1)
class Formation:
    def __init__(self,path,kill,erasure):
        self.own=path/'owner'
        self.book=path/'coord'
        self.side=path/'side'
        self.lock=path/'port'
        self.kill=kill
        self.sensor=True
        plant(self.own,'start');plant(self.side,'start','side')
        for t,a in enumerate((1,-1)):
            assert issue(self.own,self.book,t,0,a,erasure==t,True) is None
        # Old returned value is absent; the independent duty goes ahead.
        assert plant(self.side,'apply',0,0,1,0,'core')[:2]==[0,0]
        self.current=None
    @contextmanager
    def effect_boundary(self):
        with self.lock.open('a') as f:
            fcntl.flock(f,fcntl.LOCK_EX)
            try:yield
            finally:fcntl.flock(f,fcntl.LOCK_UN)
    def fault(self,grant,has_sensor):
        with self.effect_boundary():
            cut,gen,_=plant(self.own,'lease')
            assert cut==CUT and plant(self.own,'replace',gen+1,grant)=='replaced'
            # Declared sensor service of this adapter; the fault need not
            # falsify the previously seen bit to end its current qualification.
            self.sensor=has_sensor
    def context(self,t):
        lease=tuple(plant(self.own,'lease'))
        qualified=plant(self.own,'observe') if self.sensor else None
        assert not qualified or tuple(qualified[:2])==lease[:2]
        visible=qualified[2] if qualified else None
        self.current=PreviousAdapter(self.own,self.book,visible,self.kill,'core')
        self.current.side_at=1
        duty=Duty(SUB,'terminal',3)
        offers=self.current.offers(duty,t)
        ids=[e for e in HISTORIES if visible is None or prefix(e)[-1][0]==visible]
        tables={}
        for key,ls in offers.items():
            assert len(ids)==len(ls)
            tables[key]=dict(zip(ids,ls))
        bindings={key:('separate-brake',lease,key) for key in tables}
        return export(('same-brake-world',lease,visible),duty,t,1,
                      ids,tables,Row,bindings)
    def execute(self,ctx,key,t):
        self.current.apply(key,t)
        reached=self.current.observe() # old unknown pulse is not an output
        assert certifies(ctx.old,reached,3)
        return reached
    def independent(self,ctx,t):
        assert plant(self.side,'evaluate')[0][:2]==[0,0]
        return None

def correlate(old,new):
    return set(HISTORIES) if old.revision[0]==new.revision[0] else set()

def execute(path,e,c,kill):
    path.mkdir()
    s=Formation(path,kill,e)
    port=ContextualPort(s,delta,same_histories=correlate)
    prep=port.plan(s.context(CUT),CUT)
    assert prep is not None
    if c=='rebound':s.fault(3,True)
    if c=='left-only':s.fault(1,True)
    if c=='unqualified':s.fault(3,False)
    ev,action,why=port.run(prep,CUT)
    plant_state,issued=plant(s.own,'evaluate')
    should=c!='unqualified' and (c!='left-only' or e!=0)
    assert (ev is not None)==should
    assert (why is None)==(c=='stable')
    assert sum(row[0]==CUT for row in issued)==int(should)
    assert plant(s.side,'evaluate')[0][:2]==[0,0]
    if should:
        assert plant_state[:2]==[0,0] and abs(plant_state[2])<=CAP
        assert action[1]==prep.action[1] and action[0]==(c!='stable')
    return c,kill,action is not None,why is not None

if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        out=[execute(Path(tmp)/str(i),*p) for i,p in enumerate(product(
            HISTORIES,('stable','rebound','left-only','unqualified'),(False,True)))]
    print(json.dumps(out,sort_keys=True))
