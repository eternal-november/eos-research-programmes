from pathlib import Path
from dataclasses import dataclass,replace
from tempfile import TemporaryDirectory
from sys import path,executable
from subprocess import run as proc
from os import environ
import json
from functools import lru_cache
from itertools import product
from synth import solve,replay_policy

R=Path(__file__).resolve().parent
path.insert(0,str(R/'inputs'))
from coordinator import plant
path.insert(0,str(R/'brake'))
from observer import run as observer,OLD
from cuts import trace

@dataclass(frozen=True)
class Case:
    masked:tuple
    fail_capture:bool=False

@lru_cache(None)
def evaluate(case,reserve):
    with TemporaryDirectory() as p:
        base=Path(p); actuator=base/'plant'; side=base/'side'; reg=base/'reg'
        assert plant(actuator,'start')=='ready' and plant(side,'start','side')=='ready'
        old=trace(case.masked)
        for j,a in enumerate((1,1,-1,-1)):
            assert plant(actuator,'apply',j,0,a,int(j in case.masked),'direct')==[*old[j],j+1]
            if j==0 and reserve:
                cmd=[executable,'-B',str(R/'brake/observer.py'),str(actuator),str(reg),
                     'capture','source-observer','first']
                rr=proc(cmd,env={**environ,'CRASH_BEFORE_STORE':str(int(case.fail_capture))},capture_output=True)
                assert rr.returncode==(69 if case.fail_capture else 0)
                if not case.fail_capture: assert json.loads(rr.stdout)==old[0][0]
            if j==1:
                assert plant(side,'apply',0,0,1,0,'direct')==[0,0,-1,1]
        captured=observer(actuator,reg,'read','local-reader',[json.dumps(OLD)]) if reserve else None
        final=plant(actuator,'evaluate')[0][:3] # evaluator: controller is given only current speeds below
        assert final[:2]==[0,0] and plant(side,'observe')[-2:]==[0,0]
        return captured,tuple(final),old[0][0]

class Provider:
    def advance(self,s,a,budget):
        if s.phase==1:
            reserve=a=='reserve'
            c,p,expected=evaluate(s.world,reserve)
            return (replace(s,phase=2,reserve=reserve,observed=(c,p[:2]),spent=int(reserve),
                            stopped=int(reserve)>budget),)
        c,p,expected=evaluate(s.world,s.reserve)
        # A late full current-state read in this selected pair can't
        # recreate the lost pulse. Its acquisition still costs a read.
        spent=s.spent+int(a=='read-late')
        ok=p[:2]==(0,0) and (not s.query or c==expected)
        return (replace(s,phase=3,spent=spent,work=7 if ok and spent<=budget else 0),)
def run():
    pair=(Case((0,2)),Case((1,3)))
    r=[evaluate(w,False) for w in pair]
    assert r[0][1]==r[1][1] and r[0][2]!=r[1][2]
    uses=(False,True); cap=range(3)
    assert solve(Provider(),pair,(False,),cap)[:2]==(0,'skip')
    best=solve(Provider(),pair,uses,cap)
    assert best[:2]==(1,'reserve') and set(best[2].values())=={'use-present'}
    assert replay_policy(Provider(),pair,uses,best)==4
    assert solve(Provider(),pair,uses,cap,installed='skip') is None
    wide=pair+(Case((0,2),True),)
    assert solve(Provider(),wide,uses,cap) is None
    print('Brake: one timely extra capture for exact audit; none for stop; lost capture is not recoverable late.')
if __name__=='__main__':run()
