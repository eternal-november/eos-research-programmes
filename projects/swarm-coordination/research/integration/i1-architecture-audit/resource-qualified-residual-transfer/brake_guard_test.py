"""Transport the same port rule to an exact audit but not a physical pulse."""
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from unittest.mock import patch
import sqlite3,json,sys
from residual import Intake,disposition

from episode import Reject
import shape_bind as B
import verify_cut as V
import check_install as C
import edge_installed as E

A_RES=frozenset(("app-authority","local-clock","durable-intake"))
ACT_RES=frozenset(("brake/actuator/initial-pulse-authority",))
OLD="brakes/A.0/slot/0"
def source_guard(root,source,side,sink,decision,archive,policy,crash):
    # The certified scheduler made a qualified exact decision from a
    # native local view. Capture its actual offered effect (not evaluator
    # truth) at the application port before withdrawing the old actuator.
    assert decision.startswith("answer-")
    v=int(decision[-1])
    mode="qualified-reserve" if archive is not None else "qualified-gap"
    assert V.call("publish",sink,V.CLOCK,6,6)=="installed"
    with closing(V.db(sink)) as d:
        d.execute("create table intake(occ text primary key,v int,mode text,stamp int)")
        d.execute("begin immediate")
        d.execute("insert into intake values(?,?,?,6)",(OLD,v,mode))
        d.commit()
    a=V.call("write",sink,V.PRINCIPAL,OLD,mode,v,crash)
    got=a==42
    assert a in (41,42)
    _,generation,_=V.plant(source,"lease")
    # A real transfer of the physical execution capability at cut 6.
    assert V.plant(source,"replace",generation+1,1)=="replaced"
    available=A_RES
    with closing(sqlite3.connect(sink.as_uri()+"?mode=ro",uri=True)) as d:
        name,value,grade,at=d.execute("select * from intake").fetchone()
        existing=d.execute("select r.occurrence,a.hi from result r join applied a using(name)").fetchall()
    assert (name,value,grade,at)==(OLD,v,mode,6)
    assert existing==([(OLD,6)] if got else [])
    item=Intake(name,at,7,7,A_RES,True)
    take=disposition(policy,OLD,item,6,7,available,OLD if got else None)
    assert take==("historical" if got else "detached" if policy else "fence")
    with closing(V.db(sink)) as d:
        if take!="detached":d.execute("update audit set enabled=0")
    assert V.call("publish",sink,V.CLOCK,7,7)=="installed"
    r=V.call("write",sink,V.PRINCIPAL,name,grade,value,"none")
    expect=(["replay",OLD,v,6] if got else ["settled",OLD,v,7] if policy else "write not authorized")
    assert r==expect
    assert disposition(1,OLD,item,6,8,available)=="fence"
    assert disposition(1,OLD,item,6,7,available,"other/effect")=="fence"
    assert disposition(1,OLD,item,6,7,frozenset(("local-clock",)))=="fence"
    score=V.facts(sink,source,side)
    assert score=={V.AUDIT:"pass" if got or policy else "owed","stop":"pass"}
    with closing(sqlite3.connect(sink.as_uri()+"?mode=ro",uri=True)) as d:
        assert d.execute("select count(*) from applied").fetchone()==(int(got or policy),)
    return take

def physical():
    with TemporaryDirectory() as d:
        p=Path(d)/"plant";z=Path(d)/"side"
        assert V.plant(p,"start")==V.plant(z,"start","side")=="ready"
        # Durable command identity alone does not replace the old actuator.
        item=Intake(OLD,0,7,7,ACT_RES,True)
        denied=disposition(1,OLD,item,1,2,A_RES)
        assert denied=="fence"
        # Independently exercise why the old physical operation needs
        # the removed resource, using the real actuator's old scope guard.
        assert V.plant(p,"replace",1,1)=="replaced"
        assert V.plant(p,"apply",0,0,1,0,"direct")==["denied"]
        assert V.plant(p,"apply",0,1,1,0,"direct")==["denied"]
        assert V.plant(z,"apply",0,0,1,0,"direct")==[0,0,-1,1]
        assert V.plant(p,"observe")[0]==0
    print("A pending physical positive pulse cannot detach after its actual actuator permission was removed.")

def main():
    support=B.family()+B.family(force=True)+B.family(capture=False)
    k=B.bind(True)
    root=frozenset(B.Node(w) for w in support)
    image=C.compile_check(k,root,3,"brake:exact-audit-residual-after-grant-rebind")
    outcomes={}
    for force,policy,crash in product((False,True),(0,1),("before","after")):
        w=next(w for w in support if w.force==force and w.audit and w.plus is None and w.minus is None)
        with TemporaryDirectory() as d,C.dispatch(image) as port:
            r=Path(d)
            def settle(decision,source,side,sink,archive):
                return source_guard(r,source,side,sink,decision,archive,policy,crash)
            with patch.object(E,"installed",lambda:port,create=True):
                outcomes[force,policy,crash]=E.trial(r,(),w,settle)
    assert sum(x=="detached" for x in outcomes.values())==2
    assert sum(x=="historical" for x in outcomes.values())==4
    assert sum(x=="fence" for x in outcomes.values())==2
    physical()
    print("The same residual guard preserves the scoped brake audit after true grant rebind, alongside native independent stop.")
    print("Real pre-commit retry is a new local audit write; real post-commit exit is exact historical read, not re-actuation.")
if __name__=="__main__":main()
