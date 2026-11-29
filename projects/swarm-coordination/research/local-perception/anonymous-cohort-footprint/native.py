from hashlib import sha1
from pathlib import Path
import sys,sqlite3
from itertools import combinations
from dataclasses import dataclass
from pilot import supports,group_set,assignments

P=Path(__file__).resolve().parent
def load(folder):
    for row in (P/"PINS.tsv").read_text().splitlines():
        name,_,_,_,h=row.split("\t")
        b=(folder/Path(name).name).read_bytes()
        assert sha1(f"blob {len(b)}\x00".encode()+b).hexdigest()==h
    sys.path.insert(0,str(folder))
    import isolated as iso,motion_journal as j
    n=iso.load_native(folder/"native_source.py")
    return n,j.Plant(iso,n)

N,PLANT=None,None
def vec(w):
    return tuple((a.x,a.y,a.dir.name) for a in w.agents)

def pulse(w,i=None,cmd="NOOP"):
    a=[N.Action.NOOP.value]*len(w.agents)
    if i is not None:a[i]=getattr(N.Action,cmd).value
    N.step(w,a)
def start(swap):
    w=PLANT.start()
    for a,(x,y) in zip(w.agents,((1,2),(3,2),(4,4),(0,4))):
        a.x=x;a.y=y;a.dir=N.Direction.UP
    w.max_steps=100
    w._recalc_grid()
    plan=[(0,a) for a in ["FORWARD","RIGHT","FORWARD","FORWARD","RIGHT"]]
    plan += [(1,a) for a in ["RIGHT","RIGHT","FORWARD","RIGHT","FORWARD","FORWARD","RIGHT","FORWARD"]]
    plan += [(0,a) for a in ["FORWARD","RIGHT","RIGHT"]]
    obs=vec(w)
    for i,c in plan:
        if swap:pulse(w,i,c)
        else:pulse(w)
    assert vec(w)==((obs[1],obs[0])+obs[2:] if swap else obs),(vec(w),obs)
    assert w._cur_steps==len(plan)
    return w
def track_positions(w):
    return tuple(sorted(vec(w)[:2]))
def tracks(w):
    # Used only by effect plant to map a physical channel to its occupant.
    return {p:next(i for i,x in enumerate(vec(w)) if x==p) for p in track_positions(w)}
def robust(A,D):
    all_p=assignments(A)
    if not all_p:return None
    p=all_p[0];out=group_set(D,supports(A,p),p)
    images={frozenset(m[d] for d in D) for m in all_p}
    compare=set(next(iter(images))) if len(images)==1 else None
    assert compare==out
    return out

@dataclass(frozen=True)
class Case:
    name:str
    swap:bool
    mode:str
    bundle:tuple=(0,)
    binding:int=2
    grant:int=2
    blocked:bool=False

def effect(w,c,D,physical):
    # One already installed authenticated local gate per receptor. No new
    # message, and persistent identity is read at the physical effect.
    if c.mode=="local":
        author=c.binding==c.grant
        ids=sorted(D) if author else []
    else:
        ids=[] if physical is None else [tracks(w)[track_positions(w)[i]] for i in sorted(physical)]
    out={}
    for i in ids:
        old=vec(w)[i];pulse(w,i,"FORWARD");new=vec(w)[i]
        if new!=old:out[i]=new
    return out
def run(c):
    w=start(c.swap)
    O=track_positions(w)
    # Both permutations are consistent unless the timely identity cue is
    # available. Physics/trajectory oracle does not enter the anonymous read.
    A=[{0,1},{0,1}]
    if c.mode=="id":
        m={i:O.index(vec(w)[i]) for i in (0,1)}
        A=[{m[0]},{m[1]}]
    D=set(c.bundle)
    selected=robust(A,D) if c.mode!="local" else None
    if c.blocked:
        # The blocker is independently placed immediately before the effect.
        # Interlock grants identity, not a movement or receipt guarantee.
        target=w.agents[0];w.agents[3].x=target.x;w.agents[3].y=target.y-1
        w._recalc_grid()
    out=effect(w,c,D,selected)
    before=vec(w)[2];pulse(w,2,"FORWARD")
    assert before==(4,4,"UP") and vec(w)[2]==(4,3,"UP")
    expected=D if c.name in ("cohort","timely ID","local") else set()
    assert set(out)==expected,(c,out,expected)
    with sqlite3.connect(":memory:") as db:
        db.execute("create table receipts (duty text primary key, effect text)")
        db.execute("insert into receipts values('separate','forward to (4,3)')")
        if out and set(out)==D:db.execute("insert into receipts values('named','new matched action')")
        assert db.execute("select count(*) from receipts").fetchone()[0]==(2 if expected else 1)
    return O,tuple(out)

def main(folder):
    global N,PLANT
    N,PLANT=load(folder)
    assert robust([{0,1},{1},{2}],{0})=={0}
    assert robust([{0,1},{0,1},{2}],{0}) is None
    assert robust([{0,1},{0,1},{2}],{0,1})=={0,1}
    assert robust([{0,1},{0,1},{2}],{2})=={2}
    cases=[]
    for swap in (False,True):
        cases += [Case("anonymous",swap,"track"),Case("cohort",swap,"track",(0,1)),
          Case("timely ID",swap,"id"),Case("local",swap,"local"),
          Case("stale",swap,"local",binding=1),Case("blocked",swap,"local",blocked=True)]
    got=[run(c) for c in cases]
    assert len({o for o,_ in got})==1
    print("same native geometric tracks after 16 no-observation steps, including actual identity exchange")
    print("anonymous singleton withheld; both cohort and timely identity recover; preinstalled effect interlock needs no new packet")
    print(len(cases),"native arms; separate duty completes even with stale guard or collision block")
    print("synthetic local durable receipt names new effect only, not prior execution or any historical result")
if __name__=="__main__":main(Path(sys.argv[1]).resolve())
