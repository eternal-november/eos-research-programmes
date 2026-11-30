"""Actual actuator history: replaying a past grant does not authorize a new pulse."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sqlite3,json,sys
from unittest.mock import patch
from native_restart_both import Client,K

def authority_archive(db):
    # Source-side observational extension: record the chosen original
    # generation in the same source transaction. No dynamics changed.
    with sqlite3.connect(db) as d:
        d.executescript("""
           create table historical(slot int, gen int, scope int,
             primary key(slot,gen));
           create trigger original_scope after update of gen on plant
             when new.slot=1 and new.gen=1
           begin insert into historical values(new.slot,new.gen,new.scope); end;
        """)

def history(db,archived):
    if not archived:return None
    with sqlite3.connect(db) as d:
        # Fixture-exclusive actuator DB bound to this mission run. A later
        # grant is never interpreted as a certificate for the old phase.
        row=d.execute("select scope from historical where slot=1 and gen=1").fetchone()
    assert row in ((2,),(3,))
    return row[0]==2

def run_one(pack,old,archived,backend):
    with TemporaryDirectory() as t:
        root=Path(t);c=Client(pack,root,backend)
        a=root/"act";side=root/"separate"
        p=K.E.plant
        try:
            assert p(a,"start")==p(side,"start","side")=="ready"
            if archived:authority_archive(a)
            c.call("open","brake","brake")
            assert c.call("act","brake",1)==1
            assert p(a,"apply",0,0,1,0,"direct")[-1]==1
            assert p(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
            c.call("observe","brake",2,None)
            assert c.call("act","brake",2)=="reserve"
            obs=root/"obs"
            child=run([sys.executable,"-B",str(Path(K.E.__file__).parent/"brake/observer.py"),
                       str(a),str(obs),"capture","source-observer","first"],capture_output=True)
            assert child.returncode==0,(child.stdout,child.stderr)
            assert p(a,"replace",1,old)=="replaced"
            # Equivalent to a producer submitting the live qualified fact
            # without retaining the reply. Cut-3 acceptance is not durable.
            ep=p(a,"lease")
            assert ep[:2]==[1,1]
            assert not c.send(["lost-grant",("observe","brake",3,ep[2]==2),"before"])
            c.p.stdin.close()
            assert c.p.wait()==73
            del ep
            assert p(a,"replace",2,3)=="replaced"
            c.start()
            actual=p(a,"lease")
            assert actual==[1,2,3]
            physical=p(a,"evaluate")
            prior=history(a,archived)
            command=None
            if prior is not None:
                assert json.loads(c.send(["lost-grant",("observe","brake",3,prior)]))==["accepted",None]
                command=c.call("act","brake",3)
                # Model premise for phase-3 first pulse in this installation
                # was version 1. Reconstructing it is not live authorization.
                assert p(a,"apply",1,1,command,0,"direct")==["denied"]
            else:
                # No authorized old record. Direct fresh act correctly refuses
                # to move cursor past the missing old observation.
                key="advance-without-old-evidence"
                tag,msg=json.loads(c.send([key,("act","brake",3)]))
                assert tag=="refused" and msg
            assert p(a,"evaluate")==physical
            # The separate native yard run can still consume its own live
            # receipt and settle. No call depends on the brake grant.
            y=root/"yard";y.mkdir()
            sample=K.T.Config("history",3,0,0,4,3)
            c.call("open","yard","yard")
            def selected(*quote):
                assert c.call("act","yard",1)=="observe-quote"
                c.call("observe","yard",2,quote)
                return c.call("act","yard",2)
            def finished(*o):
                c.call("observe","yard",3,o)
                assert c.call("act","yard",3)=="done"
            with patch.object(K.T,"selected",selected,create=True),patch.object(K.T,"completed",finished,create=True):
                result=K.T.trial(y,sample,1,"before")
            assert result==(True,2,3,1)
            assert p(side,"observe")[-2:]==[0,0]
            return actual,physical,command,result
        finally:c.stop()

if __name__=="__main__":
    bundle=K.images()
    combined=[]
    for exec_file in ("durable_runtime.py","snapshot_runtime.py"):
        x=[run_one(bundle,old,keep,exec_file) for keep in (False,True) for old in (2,3)]
        assert all(row[:2]==x[0][:2] for row in x)
        assert [r[2] for r in x]==[None,None,1,-1]
        combined.append(x)
    assert combined[0]==combined[1]
    print("Actual former grants differ at one cut and converge to the same current actuator state.")
    print("An actuator history recovers the exact old selector command but cannot authorize its stale physical use.")
    print("Without that history, both durable executives leave the affected pulse unresolved; independent yard and stop succeed.")
