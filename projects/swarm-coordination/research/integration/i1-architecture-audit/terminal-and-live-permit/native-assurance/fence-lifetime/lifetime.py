"""Source-local journal of fenced generations, and synthetic assurance challenge."""
import sqlite3,sys,json
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path

native,admin,transfer=map(Path,sys.argv[1:4])
sys.path[:0]=list(map(str,(native,admin,transfer)))
# Older transport adapter parses these same first three arguments; it
# does not use the radio subprocess in these local lift checks.
from transport import close_left,launch_delayed,execute_delayed
from admin import install,qualified,renew
from coordinator import plant

def record(table):
    with sqlite3.connect(table) as h:
        h.executescript("""
       create table Life(seq integer primary key, beforeGen integer, beforeScope integer,
          afterGen integer, afterScope integer);
       create trigger capture_life after update of gen,scope on plant
       when old.gen != new.gen or old.scope != new.scope
       begin
       insert into Life(beforeGen,beforeScope,afterGen,afterScope)
       values(old.gen,old.scope,new.gen,new.scope);
       end;
        """)

def read(db):
    with sqlite3.connect(db) as h:
        return {"journal":list(h.execute("select * from Life order by seq")),
                "effects":list(h.execute("select * from effects order by slot")),
                "plant":list(h.execute("select * from plant"))[0]}

def endpoints(x):
    return tuple(x["fence"]),tuple(x["finish"]),tuple(x["effects"])

def valid(start,old,fence,finish,history):
    if not history or start[0]!=old or fence<old+1:return False
    state=start
    for seq,i,(seq_,given_before,scope_before,given_after,scope_after) in        ((n,n,t) for n,t in enumerate(history,1)):
        if seq!=seq_ or state!=(given_before,scope_before):return False
        if seq==1 and given_after!=fence:return False
        if given_after<fence:return False
        state=(given_after,scope_after)
    return state==finish

def simulated_countermodel(native_log):
    # This does not change a native database or arrange an invocation.
    # It describes a different possible observation history for the
    # endpoint-only certificate and an older incarnation made live.
    x=native_log.copy()
    immutable=list(x["life"])
    a,b=x["fence"]
    inserted=[(0,a,b,2,2),(0,2,2,a,b)]
    x["life"]=[(i,*row[1:]) for i,row in enumerate(immutable[:1]+inserted+immutable[1:],1)]
    return x

def fixture(root,paid,later):
    p=root/"actuator";side=root/"side"
    assert plant(p,"start")=="ready"
    assert plant(p,"apply",0,0,0,0,"direct")==[1,1,0,1]
    assert plant(p,"replace",1,0)=="replaced"
    install(p,0,"conditional");qualified(p,0,1,"Q",2,1,"scope")
    assert renew(p,0,1,"Q",2)
    record(p)
    pending=launch_delayed(root,p)
    if paid:execute_delayed(pending)
    assert close_left(p,True)==("P2" if paid else "N2")
    at_fence=tuple(read(p)["plant"][4:])
    if later:
        # Greater generation does not authorize the queued old generation.
        assert plant(p,"replace",4,2)=="replaced"
    if not paid:execute_delayed(pending)
    r=read(p)
    assert len(r["effects"])==1+paid
    assert plant(side,"start","side")=="ready"
    assert plant(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    return {"start":(2,2),"fence":at_fence,"finish":tuple(r["plant"][4:]),
            "life":r["journal"],"effects":r["effects"]}

def values(p):
    return valid(p["start"],2,p["fence"][0],p["finish"],p["life"])

def main():
    with TemporaryDirectory() as work:
        for i,(p,higher) in enumerate(product((False,True),repeat=2)):
            root=Path(work)/str(i);root.mkdir()
            good=fixture(root,p,higher)
            challenge=simulated_countermodel(good)
            assert endpoints(good)==endpoints(challenge)
            assert values(good) and not values(challenge)
            print("old already executed",p,"new generation",higher,"same endpoints|continuity",
                   endpoints(good),values(good),values(challenge),"side complete")
if __name__=="__main__":main()
