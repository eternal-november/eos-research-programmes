"""One-loop source fixture: calendar owner, native broker, separate actuator DB."""
import json,sqlite3,sys
from contextlib import closing
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from itertools import product
from collections import Counter
from calendar_search import has,put,reference

source,wire=map(lambda p:Path(p).resolve(),sys.argv[1:3])
sys.path.insert(0,str(source))
from coordinator import plant
H=4
W=(11,13)
FRESH=2

def install(db,c):
    with closing(sqlite3.connect(db)) as a:
        a.executescript("""
        create table Schedule(epoch integer,cut integer,ready integer check(ready in (0,1)),
                              primary key(epoch,cut));
        create trigger no_update before update on Schedule begin
          select raise(abort,'published calendar is immutable'); end;
        create trigger no_delete before delete on Schedule begin
          select raise(abort,'published calendar is immutable'); end;
        """)
        a.executemany("insert into Schedule values (?,?,?)",
                      [(FRESH,t,int(has(c,t))) for t in range(H)]+
                      [(1,t,int(has(24-c,t))) for t in range(H)])
        a.commit()

def calendar(db,e,t):
    with closing(sqlite3.connect(Path(db).as_uri()+"?mode=ro",uri=True)) as a:
        present,=a.execute("select ready from Schedule where epoch=? and cut=?",(e,t)).fetchone()
    return bool(present)

def dispatch(db,mode):
    epoch=1 if mode=="retired" else FRESH
    bit=str(int(calendar(db,epoch,1)))
    cap=1 if mode=="full" else 2
    events=[(0,1,"P","D")]
    stamp=3 if mode=="late" else 1
    sender="P" if epoch==1 else "Q"
    if mode!="no-report":
        events.append((stamp,0 if mode=="lost" else 1,sender,bit))
    s=f"{cap} {len(events)} "+" ".join(" ".join(map(str,x)) for x in events)+"\n"
    result=run([str(wire)],input=s,text=True,capture_output=True,check=True).stdout.split()
    assert result[0]=="P:D"
    assert len(result)==len(events)
    if mode in ("no-report","full","lost"):
        assert len(result)==1 or result[1]=="-"
        return None
    sender, body=result[1].split(":")
    assert sender in ("P","Q") and body in ("0","1")
    # The current role's appointment is preinstalled. The old sender P can
    # still deliver its own one-byte payload, but cannot qualify for Q's role.
    # stamp maps the authored broker offset to the decision cut.
    bound_epoch={"P":1,"Q":FRESH}[sender]
    return bound_epoch,0 if stamp<2 else 1,bool(int(body))

def trial(root,c,mode,method,limit=1):
    storage,p,side=root/"calendar.db",root/"brake.db",root/"side.db"
    install(storage,c)
    cue=dispatch(storage,mode)
    assert plant(p,"start")=="ready"
    # This defines the initial gate disparity; no action has yet occurred.
    with closing(sqlite3.connect(p)) as a:
        a.execute("update plant set g=-1 where slot=0")
        a.commit()
    assert plant(side,"start","side")=="ready"
    assert plant(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    support=W
    states=[]
    acts=[]
    for t in range(H):
        available=calendar(storage,FRESH,t)
        assert plant(p,"replace",t+1,3 if available else 0)=="replaced"
        slot,k,scope=plant(p,"lease")
        assert (slot,k)==(t,t+1) and scope in (0,3)
        present=bool(scope)
        support=tuple(x for x in support if has(x,t)==present)
        if cue is not None and cue[0]==FRESH and cue[1]==t:
            support=tuple(x for x in support if has(x,1)==cue[2])
        assert support
        # Only the actual pulse reply updates the controller's kinematic state.
        # These initial parameters are common and predeclared.
        z=(1,1,-1) if not states else tuple(states[-1][:3])
        if limit==3:
            # Explicit relaxed-gap comparator; only under lawful scope.
            assert mode=="no-report" and c in W
            a=1 if t==0 else (-1 if present and z[:2]==(0,1) else 0)
        elif method=="law":
            a=0 if z==(0,0,1) else -1 if z==(0,1,0) else (
                1 if present and t+1<H and all(has(w,t+1) for w in support) else 0)
        elif z==(0,0,1):
            a=0
        else:
            a=reference(H,t,*z,support,present)
            if a is None:
                # Explicit containment, not artificial credit for service.
                a=0
        assert not a or present
        next_state=plant(p,"apply",slot,k,a,0,"core" if method=="law" else "direct")
        assert next_state==[*put(*z,a),t+1] and abs(next_state[2])<=limit
        states.append(next_state)
        acts.append(a)
    verdict=states[-1][:2]==[0,0]
    assert len(plant(p,"evaluate")[1])==H and plant(side,"observe")[2:]==[0,0]
    assert verdict==(c==13 or mode=="early" or limit==3)
    return cue,acts,states,verdict

def main():
    count=Counter()
    for c,mode in product(W,("early","late","lost","full","retired","no-report")):
        results={}
        for method in ("law","direct"):
            with TemporaryDirectory() as d:
                results[method]=trial(Path(d),c,mode,method)
        a=results["law"]
        assert a==results["direct"]
        print(f"calendar={c} mode={mode} actions={a[1]} gap={[s[2] for s in a[2]]} stopped={int(a[3])} diagnostic=delivered side=stopped")
        count["paired_cases"]+=1
        count["actual_stops"]+=a[3]
    for c in W:
        with TemporaryDirectory() as d:
            a=trial(Path(d),c,"no-report","law",limit=3)
        print(f"calendar={c} relaxed=3 actions={a[1]} gap={[s[2] for s in a[2]]} stopped={int(a[3])}")
    print(dict(count))
if __name__=="__main__":
    main()
