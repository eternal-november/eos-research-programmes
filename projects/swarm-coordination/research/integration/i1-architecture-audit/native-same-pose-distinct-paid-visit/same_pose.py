"""Native occupancy erased by a round trip; closure required for dispatch."""
from contextlib import contextmanager
from itertools import product
import json
from pathlib import Path
from subprocess import Popen,PIPE,run
import sys
from tempfile import TemporaryDirectory
from native_case import N, begin, move, SUPPORT
from episode import Step, image, serialized, obs

OWNER=Path(__file__).with_name("closure.py")
SERVE=Path(__file__).with_name("serve_image.py")
F,L,R,I=N.Action.FORWARD,N.Action.LEFT,N.Action.RIGHT,N.Action.NOOP

def source(path,op,*args):
    p=run([sys.executable,"-B",str(OWNER),path,op,*args],capture_output=True,text=True,check=True)
    return json.loads(p.stdout)

def physical(w):
    return (w._cur_steps,tuple((a.x,a.y,a.dir.name) for a in w.agents),
            tuple((s.x,s.y) for s in w.shelfs))

def prefix(bearing,shelf,outcome):
    # Parent executor has no observations of these six prior ticks.
    w,o=begin("forward",bearing,shelf)
    a,e,p=(3,7,(3,2)) if o=="parked-1" else (1,6,(1,2))
    if outcome=="entered":
        assert move(w,e,F)==p and w._cur_steps==2
        move(w,e,L);move(w,e,L)
        assert move(w,e,F)==(p[0],3)
        move(w,e,L);move(w,e,L)
    else:
        for _ in range(6):move(w,2,I)
    assert w._cur_steps==7
    return w,a,e,p

def commands(first):
    assert first in {"inspect","entrant","idle","wait-then-inspect"}
    if first=="inspect":
        seq=("inspect","idle","idle","idle")
    elif first=="entrant":
        seq=("entrant","turn-clear","leave","inspect")
    elif first=="wait-then-inspect":
        seq=("idle","inspect","idle","idle")
    else:
        seq=("idle",)*4
    return seq+("cross","independent")

def apply(bundle,a):
    w,i,e,p=bundle
    if a=="idle":
        assert move(w,2,I) is None
    elif a=="inspect":
        assert move(w,i,F)==p
    elif a=="entrant":
        assert move(w,e,F)==p
    elif a=="turn-clear":
        assert move(w,e,L if p[0]==1 else R) is None
    elif a=="leave":
        assert move(w,e,F)==(0 if p[0]==1 else 4,2)
    elif a=="cross":
        assert move(w,4,F)==(2,2)
    elif a=="independent":
        assert move(w,5,F)==(4,1)
    return w._cur_steps

def exact_score(bearing,shelf,outcome,first):
    b=prefix(bearing,shelf,outcome)
    paid_existing=[2] if outcome=="entered" else []
    inspect=[]
    for a in commands(first):
        t=apply(b,a)
        if a=="entrant":paid_existing.append(t)
        if a=="inspect":inspect.append(t)
    return len(paid_existing)==1 and paid_existing[0]<=8 and len(inspect)==1 and inspect[0]<=11

def build():
    # Qualify against the live native outcome space before compiling.
    cells={}
    starts={}
    for outcome in ("entered","fenced"):
        possible={a for a in ("inspect","entrant","idle","wait-then-inspect")
                  if all(exact_score(*w,outcome,a) for w in SUPPORT)}
        assert possible
        cells[outcome]=min(possible)
        starts[outcome]={commands(a)[0] for a in possible}
    assert set(cells.values())=={"inspect","entrant"}
    assert starts=={"entered":{"idle","inspect"},"fenced":{"entrant"}}
    nodes=[None]; edges=[]
    for o,begin_action in [*cells.items(),("unknown","idle")]:
        edges.append((obs(("old-entry",o,2) if o!="unknown" else None),len(nodes)))
        for cut,a in enumerate(commands(begin_action),start=8):
            nodes.append(Step(cut,a,((obs("applied"),len(nodes)+1),)))
        nodes.append(Step(14,"end-owed" if o=="unknown" else "end-served",()))
    nodes[0]=Step(7,"read-closure",tuple(sorted(edges)))
    return image("native-entrant/same-observed-pose-and-clock",nodes)

@contextmanager
def serve(im):
    with Popen([sys.executable,"-B",str(SERVE)],stdin=PIPE,stdout=PIPE,text=True) as p:
        p.stdin.write(json.dumps([serialized(im.scope,im.nodes).decode(),im.digest])+"\n")
        p.stdin.flush()
        assert json.loads(p.stdout.readline())==["ready"]
        def wire(*msgs):
            p.stdin.write(json.dumps(msgs)+"\n");p.stdin.flush()
            return json.loads(p.stdout.readline())
        try:yield wire
        finally:p.stdin.close()

def main():
    im=build()
    for heading,shelf in SUPPORT:
        assert physical(prefix(heading,shelf,"entered")[0])==physical(prefix(heading,shelf,"fenced")[0])
    for (heading,shelf),outcome,visible in product(SUPPORT,("entered","fenced"),(False,True)):
        with TemporaryDirectory() as d,serve(im) as wire:
            q=d+"/old.sqlite"
            assert source(q,"prepare",heading,str(int(shelf)))=="queued"
            assert (source(q,"apply","old-entry","normal") if outcome=="entered"
                    else source(q,"fence","old-entry"))==outcome
            native=prefix(heading,shelf,outcome)
            assert wire("select",7)==["accepted","read-closure"]
            if visible:
                status,pose,at=source(q,"read","old-entry")
                assert at==2 and status==outcome
                if status=="entered":
                    assert tuple(pose)==native[3]
                read=("old-entry",status,at)
                assert wire("observe",8,("other-entry",status,at))[0]=="refused"
                assert wire("observe",8,("old-entry",status,4))[0]=="refused"
            else:
                read=None
            assert wire("observe",8,read)==["accepted",None]
            paid=[]
            for t in range(8,14):
                record,action=wire("select",t)
                assert record=="accepted"
                if t==8:
                    assert action==("idle" if not visible else "inspect" if outcome=="entered" else "entrant")
                assert apply(native,action)==t
                paid.append(action)
                assert wire("observe",t+1,"applied")==["accepted",None]
            assert wire("select",14)==["accepted","end-served" if visible else "end-owed"]
            assert paid[-2:]==["cross","independent"]
            assert paid.count("entrant")+(outcome=="entered")==int(visible or outcome=="entered")
            assert paid.count("inspect")==int(visible)
    print("Matched native pose, heading, shelf state and clock hide one settled or still owed visit")
    print("Qualified closure gives disjoint winning first commands; no static first command serves both")
    print("16 observation-only dispatcher trials: eight joint full floors, eight withholding branches preserve crossing and independent move")
if __name__=="__main__":
    main()
