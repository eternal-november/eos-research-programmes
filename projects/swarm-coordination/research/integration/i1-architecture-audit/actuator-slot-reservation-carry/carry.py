"""Consume the same weighted escrow in units of physical actuator slots."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import executable
from itertools import product
from collections import Counter
import sqlite3
from escrow import Ticket,receiver,hold,tx,wire
from handshake import apply_inside
from writer import plant
from coordinator import plant as invoke
from catalogue import Catalogue,Context
from native import State

R=Path(__file__).resolve().parent
RESOURCE='brake pair slot'
OLD='both stops'
def consume(file,t,expected_action=None):
    with tx(file) as db:
        cap,protected,resource,generation,window=db.execute('select * from cap').fetchone()
        if (resource,generation,window)!=(t.resource,t.generation,t.window):
            return ('changed resource',None)
        if t.duty!=OLD or t.evidence!='named live stop' or t.size!=1:
            return ('wrong duty',None)
        old=db.execute('select state from slots where name=? and token=?',(t.duty,wire(t))).fetchone()
        if old!=('held',):return ('already spent or missing',None)
        *_,slot,gen,mask=plant.get(db)
        if slot!=window:return ('wrong cut',None)
        # A fixed-command promise cannot be refreshed by selecting a
        # different directional effect. The duty-indexed one can.
        if expected_action is not None and gen==2 and mask in (1,2):
            if expected_action!=(-1 if mask==1 else 1):return ('fixed effect invalidated',None)
        db.execute("update slots set state='submitted' where name=?",(t.duty,))
        # Existing writer reads actual grant and qualifies continuation.
        # Effect commits the hold debit and actual pulse together.
        return apply_inside(db,4)

def trial(path,gen_changed,grip,fixed,crash,lost):
    p=path/'act';side=path/'side';log=path/'coord'
    assert invoke(p,'start')==invoke(side,'start','side')=='ready'
    receiver(p,1,0,RESOURCE,8,1)
    with sqlite3.connect(p) as db:db.execute('update plant set p=2,f=2')
    assert invoke(p,'replace',1,2)=='replaced'
    # Both an old real motion effect and possibly missing coordinator reply.
    q=run([executable,'-B',str(R/'source/coordinator.py'),str(log),str(p),
         '0','1','1',str(int(lost)),'direct',str(int(crash))],capture_output=True)
    assert q.returncode==(73 if crash else 0)
    t=Ticket(OLD,'named live stop',RESOURCE,8,1,1)
    assert hold(p,t)=='held'
    assert hold(p,Ticket('other',t.evidence,t.resource,t.generation,1,1))=='full'
    assert invoke(p,'replace',2,grip)=='replaced'
    if gen_changed:
        with sqlite3.connect(p) as db:db.execute('update cap set generation=9')
    result,pulse=consume(p,t,1 if fixed else None)
    expected=('changed resource' if gen_changed else
       'fixed effect invalidated' if fixed and grip==1 else
       'no_joint_policy' if lost else 'admitted')
    assert result==expected
    with sqlite3.connect(p) as db:
        assert db.execute('select state from slots').fetchone()[0]==('submitted' if pulse else 'held')
    assert invoke(side,'apply',0,0,1,0,'direct')==[0,0,-1,1]
    if pulse:
        version,action,_,policy=pulse
        assert (version,action)==(2,-1 if grip==1 else 1)
        assert consume(p,t)==('already spent or missing',None)
        assert invoke(p,'replace',3,3)=='replaced'
        prefix=()
        for slot in (2,3):
            st,k,mask=invoke(p,'lease'); obs=invoke(p,'observe')
            assert (st,k,mask)==(slot,3,3)
            prefix+=((action,(slot+1,tuple(obs[2:]),mask,True)),)
            action=policy[prefix]
            assert invoke(p,'apply',slot,k,action,0,'direct')!=['denied']
        assert invoke(p,'observe')==[4,3,0,0]
    else:
        assert len(invoke(p,'evaluate')[1])==1
    return result

def main():
    c=Counter()
    for changed,grip,fixed,crash,lost in product((False,True),(1,2),(False,True),(False,True),(False,True)):
        with TemporaryDirectory() as p:
            c[trial(Path(p),changed,grip,fixed,crash,lost)]+=1
    assert sum(c.values())==32 and c['admitted']==6
    print(dict(sorted(c.items())))
    print('Held slot survives grant rotation for the same duty, not changed resource or exact effect.')
if __name__=='__main__':main()
