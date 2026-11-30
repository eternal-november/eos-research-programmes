"""Restart real joint selector while both native fixture drivers are live."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
import json,sys
from contextlib import contextmanager,redirect_stdout
from io import StringIO
from unittest.mock import patch
import compare_joint as K
from episode import serialized

class Client:
    def __init__(self,pack,root,backend):
        self.pack={n:[serialized(v.scope,v.nodes).decode(),v.digest] for n,v in pack.items()}
        self.db=str(root/"exec.sqlite")
        self.backend=backend
        self.trace=[]
        self.serial=0
        self.interruptions=0
        self.start()
    def start(self):
        self.p=Popen([sys.executable,"-B",self.backend,self.db],stdin=PIPE,stdout=PIPE,text=True)
        self.p.stdin.write(json.dumps(self.pack)+"\n");self.p.stdin.flush()
        assert json.loads(self.p.stdout.readline())==["ready"]
    def send(self,row):
        self.p.stdin.write(json.dumps(row)+"\n");self.p.stdin.flush()
        return self.p.stdout.readline()
    def call(self,*cmd,fail=None,reacquire=None):
        self.serial+=1
        key="req-"+str(self.serial)
        if fail:
            assert not self.send([key,cmd,fail])
            self.p.stdin.close()
            assert self.p.wait()==(73 if fail=="before" else 74)
            self.start()
            self.interruptions+=1
            if reacquire is not None:
                actual=reacquire()
                assert actual==cmd[-1]
                cmd=(*cmd[:-1],actual)
        answer=json.loads(self.send([key,cmd]))
        assert answer[0]=="accepted",answer
        if fail:
            assert json.loads(self.send([key,cmd]))==answer
        self.trace.append((cmd,answer[1]))
        return answer[1]
    def stop(self):
        self.p.stdin.close()
        assert self.p.wait()==0

def run(pack,fail,sample,boundary,backend):
    with TemporaryDirectory() as d:
        parent=Path(d);c=Client(pack,parent,backend);crossover=0
        try:
            def run_brake(root,ws,w,settle):
                nonlocal crossover
                # Actual brake trial name from driver may be reused; independent
                # sessions are named from serialized local request issuance.
                name="brake-"+str(c.serial)
                assert c.call("open",name,"brake") is None
                class Port:
                    def action(self,t):return c.call("act",name,t)
                    def cross(self,t,v):
                        nonlocal crossover
                        if t!=boundary or crossover:
                            return c.call("observe",name,t,v)
                        # The source paid first pulse and side stop before
                        # either observation boundary. At cut 3 the actual
                        # later grant can be reread only under the same cut.
                        crossover+=1
                        yr=parent/"yard";yr.mkdir()
                        assert c.call("open","yard-live","yard") is None
                        def selected(*quote):
                            assert c.call("act","yard-live",1)=="observe-quote"
                            # The yard source has delivered its live quote but
                            # the selector has not consumed it yet.
                            def reacquire():
                                phase,version,grant=K.E.plant(root/"act","lease")
                                assert (phase,version)==(1,1)
                                return grant==2
                            assert c.call("observe",name,t,v,fail=fail,
                                          reacquire=reacquire if t==3 else None) is None
                            c.call("observe","yard-live",2,quote)
                            return c.call("act","yard-live",2)
                        def finished(*report):
                            c.call("observe","yard-live",3,report)
                            assert c.call("act","yard-live",3)=="done"
                        with patch.object(K.T,"selected",selected,create=True),patch.object(K.T,"completed",finished,create=True):
                            result=K.T.trial(yr,sample,1,"before")
                        want=K.T.predicted(sample,1)
                        assert result[:2]==want and result[2:]==(want[1]+1 if want[1] else 0,1)
                        c.call("close","yard-live")
                with patch.object(K.E,"installed",lambda:Port(),create=True):
                    out=K.E.trial(root,(),w,settle)
                c.call("close",name)
                return out
            with patch.object(K.V,"trial",run_brake),patch.object(K.E,"bind",side_effect=AssertionError("online search")),redirect_stdout(StringIO()) as out:
                K.V.main()
            assert "14 scoped runs preserved the separate stop" in out.getvalue()
            assert crossover==c.interruptions==1
            return c.trace
        finally:c.stop()

if __name__=="__main__":
    pack=K.images()
    samples=[K.T.Config("history",3,0,0,4,3),K.T.Config("pending-loss",3,1,0,4,3)]
    for mode in ("before","after"):
        for s in samples:
            for t in (2,3):
                one=run(pack,mode,s,t,"durable_runtime.py")
                direct=run(pack,mode,s,t,"snapshot_runtime.py")
                assert one==direct
    print("Eight paired selector restarts over first pulse and later grant while two native scopes are live.")
    print("The later grant is reacquired at its exact source cut; the paid pulse does not repeat.")
    print("Positive yard and explicit owed yard branches both preserve the independent service.")
    print("The independently written transaction-checkpoint executive matches every accepted native command and observation.")
