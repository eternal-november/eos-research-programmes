from contextlib import contextmanager,redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from subprocess import run,check_output
import os,sys,json,sqlite3
from episode import key,Reject,require
from bridge_only import compile_check,dispatch
import edge_restart as m
import verify_cut as v
import shape_bind as s

R=Path(__file__).resolve().parent

def actor(p,name,*x):
    return json.loads(check_output([sys.executable,"-B",str(R/"inputs/authoritative_plant.py"),
                                    str(p),name,*map(str,x)],text=True))

def ticket(i,cert):
    return json.dumps((i,cert,0,1,"old/first-pulse"),separators=(",",":"))

def outstanding(log,db,ticket,erased,point):
    p=run([sys.executable,"-B",str(R/"sent_worker.py"),str(log),str(db),
           ticket,str(erased),point],capture_output=True)
    assert p.returncode==73 and not p.stdout and not p.stderr
    with sqlite3.connect(log) as d:
        rows=d.execute("select * from sent").fetchall()
        assert rows==[(ticket,)] and not d.execute("select * from replies").fetchall()
    return rows

def durable_offer(path,expected,run):
    with sqlite3.connect(path.as_uri()+"?mode=ro",uri=True) as d:
        rows=d.execute("select claim from sent").fetchall()
        require(len(rows)==1 and d.execute("select count(*) from replies").fetchone()==(0,),
                "unexpected executive checkpoint")
    q=rows[0][0]
    require(q==ticket(run,expected),"intent belongs to another installed image or duty")
    return q

class Replaceable:
    def __init__(self,im,context=dispatch):
        self.image=im;self.context=context
    def __enter__(self):
        self.ctx=self.context(self.image)
        self.live=self.ctx.__enter__()
        return self
    def restart(self):
        self.live.fail()
        self.ctx.__exit__(None,None,None)
        self.__enter__()
    def __exit__(self,*err):
        self.ctx.__exit__(*err)
    def action(self,cut):return self.live.action(cut)
    def cross(self,cut,view):return self.live.cross(cut,view)

def body(arm,k,B,point,binding):
    counts=[]
    @contextmanager
    def ordinary(_):
        """Same information in a direct factored restart-capable connector.
        This is not a runnable implementation of a named published system.
        """
        cur=B
        issued=None
        class Port:
            def action(self,cut):
                nonlocal issued
                assert issued is None and all(n.phase==cut for n in cur)
                issued=k.direct(cur,"qualified","local")[0]
                return issued
            def cross(self,cut,seen):
                nonlocal issued,cur
                assert issued is not None
                cur,=(q for q in k.advance(cur,issued,"qualified","local")
                      if key(k.view(next(iter(q)),"local"))==key(seen))
                assert all(n.phase==cut for n in cur)
                issued=None
            def fail(self):pass
        yield Port()
    def invoke(root,unused,w,settle):
        claim=ticket("line-A",arm.digest)
        with Replaceable(arm,ordinary if binding=="direct" else dispatch) as c:
            def at_restart(db,side,a,erased):
                assert a==1 and actor(db,"arm",claim)=="armed"
                outstanding(root/"sent",db,claim,erased,point)
                c.restart()
                restored=durable_offer(root/"sent",arm.digest,"line-A")
                assert c.action(1)==1  # reconstruct offered instruction, never actuate here
                assert actor(db,"replace",1,3)=="replaced"
                assert actor(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
                kind,y=actor(db,"resolve",restored,erased)
                assert kind==("fresh recovery" if point=="before" else "read original")
                # The next effect is selected from observed events only. Score
                # the source independently; this data is never sent to cursor.
                assert actor(db,"resolve",claim,1-erased)==["read original",y]
                counts.append((kind,y[0]))
                return y
            with patch.object(m,"installed",lambda:c,create=True),patch.object(m,"at_restart",at_restart,create=True),patch.dict(os.environ,{"QUALIFIED_OCCURRENCE":claim}):
                result=m.trial(root,(),w,settle)
                _,effects=actor(root/"act","evaluate")
                assert len(effects)==4
                assert effects[0]==[0,int(point=="before"),1,int(w.plus==0)]
                return result
    with patch.object(v,"trial",invoke),patch.object(v,"plant",actor),patch.object(m,"plant",actor):
        with redirect_stdout(StringIO()) as report:v.main()
        assert "14 scoped runs preserved the separate stop" in report.getvalue()
        for force in (False,True):
            w=next(w for w in s.family(force=force) if w.audit and w.plus==0 and w.minus is None)
            with TemporaryDirectory() as d:
                def terminal(a,source,side,sink,archive):
                    value=int(a[-1]);mode="qualified-reserve" if archive is not None else "qualified-gap"
                    assert v.call("publish",sink,v.CLOCK,6,6)=="installed"
                    assert v.call("write",sink,v.PRINCIPAL,v.FIRST,mode,value,"none")==["settled",v.FIRST,value,6]
                    assert value==1 and v.facts(sink,source,side)=={v.AUDIT:"pass","stop":"pass"}
                invoke(Path(d),None,w,terminal)
    assert len(counts)==16 and sum(x[1]==1 for x in counts)==2
    return counts

def countermodels(im):
    out=[]
    with TemporaryDirectory() as d:
        claim=ticket("line-A",im.digest)
        another=ticket("line-B",im.digest)
        for mode in ("committed","foreign","withheld"):
            r=Path(d)/mode;r.mkdir();a=r/"plant";side=r/"side"
            assert actor(a,"start")==actor(side,"start","side")=="ready"
            assert actor(a,"arm",claim)=="armed"
            tags=outstanding(r/"sent",a,claim,1,"after" if mode=="committed" else "before")
            try:durable_offer(r/"sent","f"*64,"line-A")
            except Reject as e:assert str(e)=="intent belongs to another installed image or duty"
            else:raise AssertionError("checkpoint of wrong image admitted")
            if mode=="foreign":
                assert actor(a,"arm",another)=="armed"
                assert actor(a,"issue",another,1,"none")==[1,1,0,1]
            assert actor(a,"replace",1,1)=="replaced" # revoke + for any fresh retry
            # Simulated plant-independent side service is not held behind the
            # old command journal and remains available on a fail-closed case.
            assert actor(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
            r=actor(a,"resolve",claim,1)
            assert r=={"committed":["read original",[1,1,0,1]],"foreign":["no matching receipt"],
                       "withheld":["no live retry authority"]}[mode]
            out.append((tags,actor(a,"observe"),actor(a,"lease"),actor(a,"evaluate")[0],r))
        # Full *current* physical state and executive sent intent coincide in
        # the committed and foreign controls, including live authority.
        assert out[0][:4]==out[1][:4] and out[0][4]!=out[1][4]
        assert out[2][1][0]==0 and out[2][4]==["no live retry authority"]

def main():
    family=s.family()+s.family(force=True)+s.family(capture=False)
    k=s.bind(True);B=frozenset(s.Node(w) for w in family)
    cert=compile_check(k,B,3,"brake:restart-owned-first-slot+read-current-grant")
    countermodels(cert)
    for point in ("before","after"):
        assert body(cert,k,B,point,"installed")==body(cert,k,B,point,"direct")
    print("Actual cursor and worker replacement recover the same named pulse before or after commit; no repeated effect.")
    print("Identical executive intent and actuator state can hide a different occurrence; a revoked unsettled duty remains open.")
    print("Matched direct connector with the same endpoint proof ties. Independent stop and exact audit are separately scored.")
if __name__=="__main__":main()
