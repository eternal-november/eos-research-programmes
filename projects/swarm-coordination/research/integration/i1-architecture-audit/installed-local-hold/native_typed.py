"""Two images installed in the same dispatcher; yard effects stay in their owner."""
from contextlib import contextmanager,redirect_stdout
from itertools import product
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import json,sys
from subprocess import Popen,PIPE
from unittest.mock import patch
from episode import serialized
import typed_local as M
from scope_probe import run

R=Path(__file__).resolve().parent
KROOT=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(KROOT))
import compare_joint as K
sys.path.insert(0,str(R/"yard"))
import qualified_trial as T

@contextmanager
def install(images):
    bundle={key:[serialized(z.scope,z.nodes).decode(),z.digest] for key,z in images.items()}
    with Popen([sys.executable,"-B",str(R/"frozen_runtime.py")],stdin=PIPE,stdout=PIPE,text=True) as p:
        def raw(v):
            p.stdin.write(json.dumps(v)+"\n");p.stdin.flush()
            return json.loads(p.stdout.readline())
        assert raw(bundle)==["ready"]
        def ask(*v):
            tag,msg=raw(v)
            assert tag=="accepted",msg
            return msg
        try:yield ask
        finally:
            p.stdin.close()
            assert p.wait(timeout=6)==0

def main():
    image=M.build()
    images=K.images()
    images["yard"]=image
    outcomes=[0,0,0,0]
    with TemporaryDirectory() as d,install(images) as ask:
        r=Path(d)
        may=0
        def run_brake(root,ws,w,settle):
            nonlocal may
            n=f"brake-{may}"
            may+=1
            assert ask("open",n,"brake") is None
            class Port:
                def action(self,t):return ask("act",n,t)
                def cross(self,t,val):return ask("observe",n,t,val)
            try:
                with patch.object(K.E,"installed",lambda:Port(),create=True):return K.E.trial(root,(),w,settle)
            finally:ask("close",n)
        with patch.object(K.V,"trial",run_brake),patch.object(K.E,"bind",side_effect=AssertionError("online search")),redirect_stdout(StringIO()) as out:
            K.V.main()
        assert may==14 and "14 scoped runs preserved the separate stop" in out.getvalue()
        for i,q in enumerate(product(("history","pending-ok","pending-loss"),(2,3),(0,1),(0,1),(4,5),(2,3))):
            remote,local=run(*q,True)
            for j,c in enumerate(("before","after")):
                n=f"yard-{i}-{j}"
                ask("open",n,"yard")
                assert ask("act",n,1)=="observe-quote"
                def choice(*v):
                    ask("observe",n,2,tuple(v))
                    return ask("act",n,2)
                def finish(*z):
                    ask("observe",n,3,tuple(z))
                    assert ask("act",n,3)=="done"
                a=r/f"local-{i}-{j}";a.mkdir()
                b=r/f"direct-{i}-{j}";b.mkdir()
                x=T.trial(a,T.Config(*q),1,c,choice,finish)
                ask("close",n)
                y=T.trial(b,T.Config(*q),1,c,lambda *v:"propose-2",lambda *z:None,control=True)
                assert x==y
                paid,s,applied,side,spent=x
                assert side and paid==(q[0]!="pending-loss")
                assert s==2*local and applied==((3 if c=="before" else 2) if local else 0)
                assert spent==4*local
                if local:outcomes[int(remote)]+=1
                if not local:outcomes[2]+=1
                if local and not q[3]:outcomes[3]+=1
    assert outcomes==[12,8,172,8],outcomes
    print("One installed dispatcher retains 14 native brake paths while the changed yard proof proposes to the local effect owner.")
    print("192 paired source histories: four retained and six added robust profiles, all additions after an erased hold cue.")
    print("Ordinary local guarded dispatch matches every effect and debit. Refused consideration spends no application transport.")
    print("Deployment source access and comparison across named architectures remain open.")
if __name__=="__main__":main()
