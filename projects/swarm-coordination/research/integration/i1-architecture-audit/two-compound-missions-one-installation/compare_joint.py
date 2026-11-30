from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
from contextlib import contextmanager,redirect_stdout
from io import StringIO
from shutil import copyfile
from unittest.mock import patch
from collections import Counter
import json,sys
from episode import serialized
import yard_source_model as Y

R=Path(__file__).resolve().parent
sys.path.insert(0,str(R/"braking"))
import check_install as C
import shape_bind as B
import verify_cut as V
import edge_installed as E
sys.path.insert(0,str(R/"yard"))
import thru_dispatch as T

def images():
    k,root=Y.make()
    im=C.compile_check(k,root,2,"yard:charged-hold+actual-application-floor")
    k2=B.bind(True)
    env=B.family()+B.family(force=True)+B.family(capture=False)
    root=frozenset(B.Node(w) for w in env)
    other=C.compile_check(k2,root,3,"brake:grant+source-scoped-audit")
    return {"yard":im,"brake":other}

@contextmanager
def install(pack):
    with TemporaryDirectory() as p:
        path=Path(p)
        for n in ("episode.py","frozen_runtime.py"):
            copyfile(R/n,path/n)
        with Popen([sys.executable,"-B","frozen_runtime.py"],cwd=path,env={},
                   stdin=PIPE,stdout=PIPE,bufsize=1,text=True) as proc:
            def ask(v):
                proc.stdin.write(json.dumps(v)+"\n");proc.stdin.flush()
                return json.loads(proc.stdout.readline())
            def ok(*row):
                tag,item=ask(row)
                assert tag=="accepted",item
                return item
            bundle={n:[serialized(v.scope,v.nodes).decode(),v.digest] for n,v in pack.items()}
            assert ask(bundle)==["ready"]
            tally=Counter();serial=0
            @contextmanager
            def opened(scope):
                nonlocal serial
                serial+=1
                name=f"session-{serial}"
                assert ok("open",name,scope) is None
                tally[scope]+=1
                class Port:
                    def action(self,cut):return ok("act",name,cut)
                    def cross(self,cut,seen):return ok("observe",name,cut,seen)
                    def refuse(self,cut,seen):
                        assert ask(("observe",name,cut,seen))==["refused","unqualified observation for current cut"]
                try:yield Port()
                finally:ok("close",name)
            try:
                # Both scopes really coexist; a qualified quote at one
                # source is not a legal observation at the other.
                with opened("yard") as y,opened("brake") as b:
                    assert y.action(1)=="observe-quote" and b.action(1)==1
                    q=("n",0,4,2,0)
                    b.refuse(2,q); y.refuse(2,None)
                    y.cross(2,q);b.cross(2,None)
                    assert y.action(2)==0
                yield opened,tally
            finally:
                proc.stdin.close()
                assert proc.wait(timeout=8)==0

def run():
    pack=images()
    with install(pack) as (open_run,tally):
        yd=T.trial
        def yard(root,w,b,c):
            with open_run("yard") as port:
                def selected(*q):
                    assert port.action(1)=="observe-quote"
                    port.cross(2,q)
                    return port.action(2)
                def finish(*obs):
                    port.cross(3,obs)
                    assert port.action(3)=="done"
                with patch.object(T,"selected",selected,create=True),patch.object(T,"completed",finish,create=True):
                    return yd(root,w,b,c)
        with patch.object(T,"trial",yard),redirect_stdout(StringIO()) as native:
            T.main()
        assert native.getvalue().splitlines()[:2]==[
            "Fixed source: 20 delivery-plus-application profiles when commit survives a lost reply.",
            "If the admitted crash may occur before commit, one reserved cut reduces the robust full-floor set to four profiles."]
        def brake(root,ws,w,settle):
            with open_run("brake") as port,patch.object(E,"installed",lambda:port,create=True):
                return E.trial(root,(),w,settle)
        with patch.object(V,"trial",brake),patch.object(E,"bind",side_effect=AssertionError("online search")),redirect_stdout(StringIO()) as checked:
            V.main()
        assert "14 scoped runs preserved the separate stop" in checked.getvalue()
        assert tally=={"yard":289,"brake":15}
    print("One process, two frozen mission scopes, 288 compound yard runs and 14 actual brake paths.")
    print("Yard: 20 full-floor profiles at zero tail; four robust under both real application exits at one-cut tail.")
    print("Brake: the authorized later grant and native observation still choose the scoped suffix; the separate stop is preserved.")
    print("Cross-scope observations reject. No proof-side state or online model in the installed selector.")
    print("This is model-qualified development coverage, not an independent transfer or named-stack benchmark.")
if __name__=="__main__":run()
