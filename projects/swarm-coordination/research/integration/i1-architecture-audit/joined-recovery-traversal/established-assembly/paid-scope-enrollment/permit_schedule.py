"""Use the pinned MOSAIC packet model at the joined route-permit boundary."""
from pathlib import Path
from fractions import Fraction as Q
from types import SimpleNamespace
from functools import lru_cache
import numpy as np
from model_capture import Engine,Expr,flat,from_source

WHO=('P','J')
TASKS=('grant','entry')

def direct(slots,prior,size=6):
    return next((t for t in slots if size<=5 or not prior or Q(t)-Q('11.875')>1),None)

@lru_cache(None)
def published(slots,prior,size=6):
    code=from_source(Path(__file__).with_name('MOSAICSolver.py'))
    length=len(slots)+3
    allowed={k:{x:{y:0 for y in WHO} for x in WHO} for k in range(length)}
    for k in range(len(slots)):allowed[k]['P']['J']=6
    B=SimpleNamespace(
        ComputationTime={m:{a:1 if m=='entry' and a=='J' else length+1 for a in WHO}
                         for m in TASKS},
        ComputationLoad={m:{a:1 for a in WHO} for m in TASKS},
        EnergyCost={m:{a:0 for a in WHO} for m in TASKS},
        InitialInformation={m:{a:int((m,a)==('grant','P')) for a in WHO} for m in TASKS})
    T=SimpleNamespace(OptionalTasks={'grant':True,'entry':False},TaskReward={m:0 for m in TASKS},
        IncompatibleTasks=[],DependencyList={'entry':[['grant']]},
        ProductsSize={'grant':size,'entry':6})
    M=SimpleNamespace(Thor=length,AgentCapabilities=B,Tasks=T,CommWindowsBandwidth=allowed,
       CommEnergyCost={k:{x:{y:0 for y in WHO} for x in WHO} for k in range(length)},
       _verbprint=lambda _:None,Options={'Packet Comms':True,
         'CostFunction':{'energy':0,'total_task_reward':1,'total_time':0}})
    E=Engine()
    lib=SimpleNamespace(LpProblem=E.Problem,LpVariable=SimpleNamespace(dicts=E.vars),
        LpBinary='binary',LpMinimize='min',lpSum=lambda xs:sum(flat(xs),Expr()))
    ns={'pulp':lib,'np':np,'time':SimpleNamespace(clock=lambda:0)}
    exec(code,ns)
    ns['setUp'](M)
    for k,s in enumerate(slots):
        # Add the older reserved receiver traffic and each selected packet
        # in the inclusive physical time window to BOTH candidate models.
        a=sum((size*M.C['P']['J']['grant'][j] for j,t in enumerate(slots)
               if Q(0)<=Q(s)-Q(t)<=1),Expr())
        used=int(bool(prior and Q(0)<=Q(s)-Q('11.875')<=1))
        E+=(a+used<=6,'inclusive receiver credit')
    objective=sum(((k+1)*M.C['P']['J']['grant'][k] for k in range(len(slots))),Expr())
    E._objective=objective
    answer=E.run()
    if answer is None:return None
    scheduled=[slots[k] for typ,key in answer if typ=='C' for (u,v,msg,k) in (key,)
              if (u,v,msg)==('P','J','grant')]
    assert len(scheduled)==1,answer
    return scheduled[0]

if __name__=='__main__':
    for ss in (('12.875',),('12.875','13.0')):
        for prior in (False,True):
            a=published(ss,prior)
            assert a==direct(ss,prior),(ss,prior,a)
            print(ss,prior,a)
