from pathlib import Path
from hashlib import sha1
from functools import lru_cache
import sys, sqlite3
from identity import checked,adaptive_cover,fixed_cover,partition,target
import numpy as np

N,plant=None,None
X=(1,3,5,7)
CUT=90

def load(folder):
    for row in Path(__file__).with_name("PINS.tsv").read_text().splitlines():
        name,_,_,_,h=row.split("\t")
        b=(folder/Path(name).name).read_bytes()
        assert sha1(f"blob {len(b)}\x00".encode()+b).hexdigest()==h
    sys.path.insert(0,str(folder))
    import isolated as iso,motion_journal as j
    n=iso.load_native(folder/"native_source.py")
    return n,j.Plant(iso,n)

def pulse(w,i=None,action="NOOP"):
    actions=[N.Action.NOOP.value]*len(w.agents)
    if i is not None:actions[i]=getattr(N.Action,action).value
    N.step(w,actions)

def prepare(M):
    w=plant.start(); N.Agent.counter=0
    w.grid_size=(9,9);w.n_agents=5
    w.grid=np.zeros((2,9,9),dtype=int);w.highways=np.zeros((9,9),dtype=bool)
    w.agents=[N.Agent(x,y,N.Direction.UP,0) for x,y in [(x,4) for x in X]+[(8,8)]]
    assert [a.id for a in w.agents]==[1,2,3,4,5]
    w.max_steps=1000
    w._recalc_grid()
    for i in range(4):
        for a in ("RIGHT","RIGHT","FORWARD","FORWARD","FORWARD","RIGHT","RIGHT"):
            pulse(w,i,a)
        assert (w.agents[i].x,w.agents[i].y)==(X[i],7)
    for i in range(4):
        a=w.agents[i];x=X[M.index(i)]
        pulse(w,i,"FORWARD")
        if a.x!=x:
            turn="RIGHT" if a.x<x else "LEFT"
            pulse(w,i,turn)
            for _ in range(abs(x-a.x)):pulse(w,i,"FORWARD")
            pulse(w,i,"LEFT" if turn=="RIGHT" else "RIGHT")
        for _ in range(2):pulse(w,i,"FORWARD")
        assert (a.x,a.y,a.dir)==(x,4,N.Direction.UP)
    assert w._cur_steps<=CUT
    while w._cur_steps<CUT:pulse(w)
    assert tuple((a.x,a.y,a.dir.name) for a in sorted(w.agents[:4],key=lambda a:a.x))==tuple((x,4,"UP") for x in X)
    return w

def read(w,track,kind):
    # Source delivers persistent actor identity for this slot, not the fixture
    # index for the hypothesis. Calibration and authorization are premises.
    v=next(a.id-1 for a in w.agents if (a.x,a.y)==(X[track],4))
    return v if kind=="id" else int(v==0)

def trial(M,truth,kind,B,mode,changed=False):
    w=prepare(truth)
    # Separate old service gets its scheduled cut regardless of queries.
    pulse(w,4,"FORWARD");assert (w.agents[4].x,w.agents[4].y)==(8,7)
    pending=M
    schedule=fixed_cover(M,kind,B)[1] if mode=="fixed" else None
    gets=0
    while target(pending) is None and gets<B:
        j=schedule[gets] if mode=="fixed" else adaptive_cover(pending,kind,B-gets)[1]
        answer=read(w,j,kind)
        pulse(w);gets+=1
        pending=partition(pending,j,kind)[answer]
    dest=target(pending)
    with sqlite3.connect(":memory:") as db:
        db.execute("create table duties(name primary key,tick)")
        db.execute("insert into duties values('side',?)",(CUT+1,))
        if dest is not None:
            body=next(i for i,a in enumerate(w.agents) if (a.x,a.y)==(X[dest],4))
            pulse(w,body,"FORWARD")
            assert body==0 and (w.agents[0].x,w.agents[0].y)==(X[dest],3)
            db.execute("insert into duties values('named',?)",(w._cur_steps,))
            assert w._cur_steps<=CUT+2+B
        assert db.execute("select tick from duties where name='side'").fetchone()==(CUT+1,)
    return dest is not None

def main(folder):
    global N,plant
    N,plant=load(folder)
    base,amended=checked()
    arms=[
      (base,"id",2,"adaptive",True),
      (base,"id",2,"fixed",False),
      (base,"member",2,"adaptive",False),
      (amended,"id",2,"adaptive",False),
      (amended,"id",3,"adaptive",True)]
    n=0
    for M,kind,B,mode,guarantee in arms:
        good=sum(trial(M,w,kind,B,mode) for w in M)
        assert (good==len(M))==guarantee
        print(len(M),kind,B,mode,good,"named duties"); n+=len(M)
    print(n,"separate native duties committed across identical geometric cuts")
if __name__=="__main__":main(Path(sys.argv[1]).resolve())
