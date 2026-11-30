"""Development transport calibration, deliberately not a physical source test."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen, PIPE
import sys
from itertools import product
from episode import Step,image,serialized,obs

def images():
    result={}
    for scope,first in (("yard","cutoff-read"),("brake","check-pulse")):
        v=image(scope,[
            Step(1,first,((obs((scope,"absent")),1),(obs((scope,"paid")),2))),
            Step(2,"unresolved",()), Step(2,"done",())])
        result[scope]=[serialized(v.scope,v.nodes).decode(),v.digest]
    return result

def trial(e,place,first):
    with TemporaryDirectory() as d:
        f=str(Path(d)/"events.db")
        peers=("yard","brake") if first=="yard" else ("brake","yard")
        signals={"yard":("yard","absent"),"brake":("brake","paid")}
        def boot():
            p=Popen([sys.executable,"-B","durable_runtime.py",f],
                     stdin=PIPE,stdout=PIPE,text=True)
            p.stdin.write(json.dumps(images())+"\n");p.stdin.flush()
            assert json.loads(p.stdout.readline())==["ready"]
            return p
        def ask(p,key,*cmd,fail=None):
            p.stdin.write(json.dumps([key,cmd] if fail is None else [key,cmd,fail])+"\n")
            p.stdin.flush()
            s=p.stdout.readline()
            if fail is not None:
                assert not s and p.wait()==(73 if fail=="before" else 74)
                p.stdin.close()
                return None
            return json.loads(s)
        p=boot()
        for k in peers:
            assert ask(p,k+"-root","open",k,k)==["accepted",None]
        op=("act",peers[0],1) if place=="offer" else ("observe",peers[0],2,signals[peers[0]])
        for k in peers:
            if k!=peers[0] or place!="offer":
                assert ask(p,k+"-off","act",k,1)[0]=="accepted"
        assert ask(p,"interrupted",*op,fail=e) is None
        p=boot()
        restored=ask(p,"interrupted",*op)
        assert restored[0]=="accepted"
        assert ask(p,"interrupted",*op)==restored
        assert ask(p,"interrupted","close",peers[1])[0]=="refused"
        if place=="offer":
            assert ask(p,peers[0]+"-seen","observe",peers[0],2,signals[peers[0]])==["accepted",None]
        # Another live run is still at its own pending observation.
        assert ask(p,peers[1]+"-seen","observe",peers[1],2,signals[peers[1]])==["accepted",None]
        for k,v in {"yard":"unresolved","brake":"done"}.items():
            assert ask(p,k+"-tail","act",k,2)==["accepted",v]
        assert ask(p,"end","close",peers[0])==["accepted",None]
        assert ask(p,"retired","open",peers[0],peers[0])==["refused","retired run identifier cannot be reopened"]
        p.stdin.close()
        assert p.wait()==0

if __name__=="__main__":
    for arms in product(("before","after"),("offer","outcome"),("yard","brake")):
        trial(*arms)
    print("Eight real selector exits restore two simultaneously live, independently indexed cursors.")
    print("No actuator is invoked by transcript replay; a pending action still needs a native source settlement proof.")
