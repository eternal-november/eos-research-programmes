"""Reuse exact #960 effect source and #979/959 decisions; install their crossing."""
from contextlib import contextmanager
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import fcntl,sys,json
from dataclasses import dataclass

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'pinned'))
# The unmodified #979 check takes its pinned source root from argv at import.
sys.argv[1:]=[str(root/'pinned')]
from live_amendment import BOTH,delta,Row
from coupled import invoke,prospect,ORDERS,CASES,Adapter
from stack import Duty,certifies
from source import OLD
from runtime import export,ContextualPort

@dataclass(frozen=True)
class Revision:
    lease:tuple
    geometry:tuple
    law:str='held-in-warehouse-v1'
    support:str='had-payment-x-single-exit-v1'

def supports_same_history(before,after):
    # These exact six global branch keys are the named common history
    # correspondence of #979: "same old effect" × "same later crash mode".
    # Neither the controller nor bridge learns which key is true.
    if (before.revision.law,before.revision.support)!=(after.revision.law,after.revision.support):
        return set()
    return set(product((False,True),CASES))

class Warehouse:
    def __init__(self,db,crash,limit=6):
        self.db,self.crash,self.limit=db,crash,limit
        self.lock=db.with_suffix('.port')
    @contextmanager
    def effect_boundary(self):
        with self.lock.open('a') as fd:
            fcntl.flock(fd,fcntl.LOCK_EX)
            try:yield
            finally:fcntl.flock(fd,fcntl.LOCK_UN)
    def fault(self,cut):
        with self.effect_boundary():
            # A real fault is published, not vetoed by failed recertification.
            assert invoke(self.db,'switch',cut)=='switched'
    def context(self,t):
        view=invoke(self.db,'view',t)
        grant,world=view
        rev=Revision(tuple(grant),(world[0],tuple(map(tuple,world[1]))))
        duty=Duty(OLD,'exact',self.limit)
        ids=list(product((False,True),CASES))
        # Original authored source-cover function executes actual pinned native
        # motion to predict consequences on the allowed local state/branches.
        tables={p:{h:prospect(view,order,*h,self.limit) for h in ids}
                for p,order in ORDERS.items()}
        bindings={a:(rev.lease, ORDERS[a], rev.law) for a in tables}
        return export(rev,duty,t,5,ids,tables,Row,bindings)
    def execute(self,ctx,action,t):
        # No unchecked fallback. Adapter uses a source-owned transaction plus
        # guard; current captured lease is enforced by the actual operation.
        a=Adapter(self.db,self.crash,self.limit)
        a.grant=ctx.revision.lease
        ev=a.apply(action,t)
        ledger=invoke(self.db,'read',6)
        assert ev is not None and tuple(ledger[OLD][1])==ev.witness
        assert set(ledger)=={OLD,'side'} and ledger['side'][0]<=ctx.side_due
        return ledger
    def independent(self,ctx,cut):
        # Separate proven path and authority; does not mark the old duty paid.
        for t in (3,4):assert invoke(self.db,'side',t)[0]=='moved'
        return invoke(self.db,'read',6)

def run_case(db,earlier,changed,mode,tight):
    invoke(db,'init',-1)
    if earlier:invoke(db,'old',0,0,0,'after',crash='after')
    else:invoke(db,'ambient',0,crash='after')
    source=Warehouse(db,'none' if earlier else mode,6)
    source.fault(1)
    door=ContextualPort(source,delta,same_histories=supports_same_history)
    prepared=door.plan(source.context(3),3)
    assert prepared and prepared.action=='old-first'
    if changed:source.fault(2)
    if tight:source.limit=5
    ledger,ran,why=door.run(prepared,3)
    assert ('side' in ledger) and ledger['side'][0]<=5
    if changed and tight:
        assert not earlier and ran is None and why and OLD not in ledger
    elif changed:
        assert ran=='side-first' and why and OLD in ledger
        assert ledger[OLD][1][1]==(0 if earlier else 2)
    else:
        assert ran=='old-first' and why is None and OLD in ledger
        assert ledger[OLD][1][1]==(0 if earlier else 1)
    return ("tight" if tight else "changed" if changed else "stable",
            mode,ran,why is not None,sorted(ledger))

def main():
    out=[]
    with TemporaryDirectory() as t:
        for early,change,mode in product((False,True),(False,True),CASES):
            out.append(run_case(Path(t)/str(len(out)),early,change,mode,False))
        out.append(run_case(Path(t)/'tight',False,True,'before',True))
    print(json.dumps(out,sort_keys=True))

if __name__=='__main__':main()
