"""An adaptation of two existing modules; authority, physical effect, immutable reply."""
import os
import sys
import sqlite3
import json
from contextlib import closing
from pathlib import Path
import motion_journal as j
import kernel as k
SRC=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(SRC))
import isolated as iso
n=iso.load_native(SRC/'native_source.py')
LAW=j.LAW
OLD=j.OLD

class Plant(j.Plant):
    def start(self):
        w=super().start()
        a=w.agents[2]
        a.x,a.y,a.dir=1,3,n.Direction.RIGHT
        z=n.Agent(2,1,n.Direction.DOWN,0)
        w.agents.append(z)
        # Keep the initial A target open and allow unrelated plant action
        # to occupy the first backup target (2,2) before settlement.
        z.x,z.y,z.dir=2,1,n.Direction.DOWN
        w.n_agents=5
        w._recalc_grid()
        return w
    def step(self,w,actor):
        a=[n.Action.NOOP.value]*5
        a[actor]=n.Action.FORWARD.value
        n.step(w,a)
        tar=w.agents[actor]
        return (w._cur_steps,actor,tar.x,tar.y)

# A fifth robot is positioned out of A's target before the common move.
# Addition here is explicit, identical in both histories, and the native
# graph is still within the one-motion-per-weak-component adapter.
class Native(Plant):
    def start(self):
        w=super().start()
        z=w.agents[4];z.x,z.y,z.dir=3,2,n.Direction.LEFT
        w._recalc_grid()
        return w
plant=Native(iso,n)

def movement(db,actor):
    w=plant.native(db)
    before=(w.agents[actor].x,w.agents[actor].y)
    result=plant.step(w,actor)
    assert result[2:]!=before
    db.execute('insert into motion values(?,?,?)',(result[0],actor,j.enc(result)))
    return result

def init(db):
    db.executescript("""
    CREATE TABLE lease (actor INTEGER, generation INTEGER, physical INTEGER);
    INSERT INTO lease VALUES (10,0,0);
    CREATE TABLE origins (key TEXT PRIMARY KEY, actor INTEGER,
      generation INTEGER, physical INTEGER, phase INTEGER);
    """)
def read(db):
    return tuple(db.execute('select * from lease').fetchone())
def transition(db,to):
    db.execute('begin immediate')
    before=read(db)
    assert (before,to) in [((10,0,0),(11,1,1)),((11,1,1),(10,2,2))]
    if to[1]==2:
        effect=movement(db,4)
        assert effect[2:]==(2,2) # physical takeover condition
    db.execute('update lease set actor=?, generation=?, physical=?',to)
    db.commit()

def apply(db,principal,epoch,route,phase,crash,arm):
    db.execute('begin immediate')
    receipt=j.resolved(db,OLD)
    origin=db.execute('select actor,generation,physical,phase from origins where key=?',(OLD,)).fetchone()
    actual=read(db)
    assert (origin is None)==(receipt is None)
    same_generation=(principal,epoch,route)==actual
    if arm=='principal_only':
        allowed=principal==actual[0]
    else:
        allowed=same_generation
    w=plant.native(db)
    agent=w.agents[route]
    z=agent.req_action;agent.req_action=n.Action.FORWARD
    x,y=agent.req_location(w.grid_size);agent.req_action=z
    ready=(x,y)!=(agent.x,agent.y) and not w.grid[0,y,x]
    if arm=='core':
        prior=k.State(k.Context(actual[0] if allowed else 0),
            k.Content(int(ready),None if receipt is None else ('closed',origin[3],origin[0])))
        if receipt is not None:
            after,out=k.step(prior,('inspect',principal),phase)
            assert out==('historical',('closed',origin[3],origin[0])) and after==prior
        elif allowed and not ready:
            db.rollback();return ('unavailable',None)
        else:
            after,out=k.step(prior,('apply',principal),phase)
            assert out[0]==('fresh' if allowed else 'stale')
            if allowed: assert after.facts.receipt==('closed',phase,principal)
    # Direct rule starts from the same journal and same atomic effect
    # authority; it does not call the context/content kernel.
    if receipt is not None:
        db.rollback()
        return ('historical',receipt)
    if not allowed:
        db.rollback()
        return ('stale',None)
    if not ready:
        db.rollback()
        return ('unavailable',None)
    result=movement(db,route)
    db.execute('insert into receipt values (?,?,?,?)',(OLD,LAW,result[0],j.enc(result)))
    db.execute('insert into origins values (?,?,?,?,?)',(OLD,principal,epoch,route,phase))
    if crash=='before':os._exit(51)
    db.commit()
    if crash=='after':os._exit(52)
    return ('fresh',result)

if __name__=='__main__':
    _,_,path,op,*args=sys.argv
    with closing(j.connect(path)) as db:
        if op=='apply':
            *first,crash,arm=args
            print(json.dumps(apply(db,*map(int,first),crash,arm)))
        elif op=='ambient':
            db.execute('begin immediate')
            print(json.dumps(movement(db,int(args[0]))))
            db.commit()
            if len(args)>1:os._exit(52)
        elif op=='transition':
            transition(db,tuple(map(int,args)))
        elif op=='current':
            # Authenticated local deployment boundary, not a remote notice.
            print(json.dumps(read(db)))
