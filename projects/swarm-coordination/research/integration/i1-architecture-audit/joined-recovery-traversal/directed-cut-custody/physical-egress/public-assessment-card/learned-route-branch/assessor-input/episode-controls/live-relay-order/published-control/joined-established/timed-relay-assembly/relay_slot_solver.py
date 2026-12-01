"""Re-use the pinned MOSAIC packet model at the actual relay receipt."""
from pathlib import Path
from fractions import Fraction as Q
from types import SimpleNamespace as S
from functools import lru_cache
import numpy as np
from model_capture import Engine,Expr,flat,from_source

WHO=('relay','sink')
TASKS=('receipt','settle')
SIZE=6
CODE=from_source(Path(__file__).with_name('MOSAICSolver.py'))

def charge(t,older):
    return sum(n for s,n in older if Q(0)<=Q(t)-Q(s)<=1)

def direct(slots,older):
    return next((s for s in slots if charge(s,older)+SIZE<=6),None)

@lru_cache(None)
def published(slots,older):
    length=len(slots)+3
    allowed={k:{x:{y:0 for y in WHO} for x in WHO} for k in range(length)}
    for k in range(len(slots)):allowed[k]['relay']['sink']=SIZE
    B=S(ComputationTime={m:{a:1 if (m,a)==('settle','sink') else length+1 for a in WHO}
                   for m in TASKS},
        ComputationLoad={m:{a:1 for a in WHO} for m in TASKS},
        EnergyCost={m:{a:0 for a in WHO} for m in TASKS},
        InitialInformation={m:{a:int((m,a)==('receipt','relay')) for a in WHO} for m in TASKS})
    T=S(OptionalTasks={'receipt':True,'settle':False},TaskReward={m:0 for m in TASKS},
        IncompatibleTasks=[],DependencyList={'settle':[['receipt']]},
        ProductsSize={m:SIZE for m in TASKS})
    M=S(Thor=length,AgentCapabilities=B,Tasks=T,CommWindowsBandwidth=allowed,
       CommEnergyCost={k:{x:{y:0 for y in WHO} for x in WHO} for k in range(length)},
       _verbprint=lambda _:None,Options={'Packet Comms':True,
         'CostFunction':{'energy':0,'total_task_reward':1,'total_time':0}})
    E=Engine()
    lib=S(LpProblem=E.Problem,LpVariable=S(dicts=E.vars),LpBinary='binary',
           LpMinimize='min',lpSum=lambda xs:sum(flat(xs),Expr()))
    ns={'pulp':lib,'np':np,'time':S(clock=lambda:0)}
    exec(CODE,ns)
    ns['setUp'](M)
    for k,t in enumerate(slots):
        a=sum((SIZE*M.C['relay']['sink']['receipt'][j] for j,s in enumerate(slots)
                if Q(0)<=Q(t)-Q(s)<=1),Expr())
        E+=(a+charge(t,older)<=6,'inclusive physical receiver capacity')
    E._objective=sum(((k+1)*M.C['relay']['sink']['receipt'][k] for k in range(len(slots))),Expr())
    result=E.run()
    if result is None:return None
    sched=[slots[key[-1]] for item,key in result if item=='C' and key[:3]==('relay','sink','receipt')]
    assert len(sched)==1
    return sched[0]
