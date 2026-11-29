"""Selected native warehouse actuator and its current-grant consuming guard."""
import json,os,sys
from pathlib import Path
from contextlib import closing
import motion_journal as j
import isolated as iso
n=iso.load_native(Path(__file__).resolve().with_name('native_source.py'))
A=n.Action
OLD='old-42'
LAW='warehouse-old-duty'
GOALS={0:(2,1),1:(2,2),2:(2,3)}
SIDE=3
class Plant(j.Plant):
    def start(self):
        w=super().start()
        n.Agent.counter=0
        R=n.Direction.RIGHT
        w.agents=[n.Agent(1,1,R,0),n.Agent(1,2,R,0),n.Agent(2,4,n.Direction.UP,0),
                  n.Agent(1,3,R,0),n.Agent(3,2,n.Direction.LEFT,0)]
        w.n_agents=5;w._recalc_grid()
        return w
    def step(self,w,actor):
        cmd=[A.NOOP.value]*5
        cmd[actor]=A.FORWARD.value
        n.step(w,cmd)
        a=w.agents[actor]
        return (w._cur_steps,actor,a.x,a.y)
    def from_view(self,v):
        w=self.start()
        w._cur_steps=v[0]
        for a,(x,y,d) in zip(w.agents,v[1]):
            a.x,a.y,a.dir=x,y,n.Direction(d)
        w._recalc_grid()
        return w
plant=Plant(iso,n)
def step_record(db,actor):
    w=plant.native(db)
    v=(w.agents[actor].x,w.agents[actor].y)
    result=plant.step(w,actor)
    if result[2:]==v:return None
    db.execute('insert into motion values (?,?,?)',(result[0],actor,j.enc(result)))
    return result

def apply(db,k,t,value=None,crash='none'):
    db.execute('begin immediate')
    if k=='init':
        db.execute('create table lease (epoch int, carrier int)')
        db.execute('insert into lease values (0,0)')
        db.execute('create table paid (subject text primary key, t int, result text)')
        db.commit()
        return 'initialized'
    if k=='switch':
        before=db.execute('select * from lease').fetchone()
        assert before in ((0,0),(1,1))
        if before==(1,1):assert step_record(db,4)[2:]==GOALS[1]
        db.execute('update lease set epoch=?,carrier=?',(before[0]+1,before[1]+1))
        db.commit();return 'switched'
    if k=='view':
        out=[db.execute('select * from lease').fetchone(),plant.snapshot(plant.native(db))]
        db.rollback();return out
    if k=='read':
        out={key:(when,json.loads(res)) for key,when,res in db.execute('select * from paid')}
        db.rollback();return out
    if k=='ambient':
        assert step_record(db,0)[2:]==GOALS[0]
        db.commit();os._exit(52)
    if k=='side':
        res=step_record(db,SIDE)
        if res is None:
            db.rollback();return ['blocked']
        if res[2:]==(3,3):
            db.execute('insert into paid values(?,?,?)',('side',t,j.enc(res)))
        db.commit();return ['moved',res]
    assert k=='old'
    got=db.execute('select result from paid where subject=?',(OLD,)).fetchone()
    if got:
        db.rollback();return ['historical',json.loads(got[0])]
    assert value is not None
    epoch,actor=value
    if tuple(value)!=db.execute('select * from lease').fetchone():
        db.rollback();return ['retired']
    res=step_record(db,actor)
    if res is None:
        db.rollback(); return ['blocked']
    assert res[2:]==GOALS[actor]
    db.execute('insert into paid values(?,?,?)',(OLD,t,j.enc(res)))
    if crash=='before':os._exit(51)
    db.commit()
    if crash=='after':os._exit(52)
    return ['applied',res]

if __name__=='__main__':
    path,op,t,*rest=sys.argv[1:]
    value=None if not rest else tuple(map(int,rest[:2]))
    crash='none' if len(rest)<3 else rest[2]
    with closing(j.connect(path)) as d:
        print(json.dumps(apply(d,op,int(t),value,crash)))
