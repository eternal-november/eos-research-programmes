"""Check the same native forecast with and without its lawful shared pairing."""
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from dataclasses import replace

from warehouse import Warehouse,invoke,ORDERS,CASES,prospect
from joint_export import observed,normal_form
from joint_source import JointFailure

def check():
    with TemporaryDirectory() as t:
        d=Path(t)/'source'
        invoke(d,'init',-1)
        invoke(d,'ambient',0,crash='after')
        w=Warehouse(d,'none')
        # This is the original source and its existing before/after scope.
        w.fault(1); w.fault(2)
        ctx=w.context(3)
        view=invoke(d,'view',3)
        ids=tuple(product((False,True),CASES))
        raw=observed(ctx.revision,view,ids,ORDERS,prospect,6)
        domain=tuple((ctx.revision,p,h) for p in ORDERS for h in ids)
        match=lambda u,v:u.anchor==v.anchor
        good=normal_form(raw,domain,match)
        assert all(tuple(good[(ctx.revision,p,h)] for h in ids)==ctx.offers[p]
                   for p in ORDERS)
        i,j=next((i,j) for i,(_,u,s) in enumerate(raw) for j,(_,v,t) in enumerate(raw)
                 if u.anchor[1]==v.anchor[1]=='old-first'
                 and s.side_tick is None and t.side_tick is not None)
        swap=list(raw)
        x,u,s=swap[i]; y,v,t=swap[j]
        swap[i]=(x,u,t); swap[j]=(y,v,s)
        assert Counter(q for _,_,q in raw)==Counter(q for _,_,q in swap)
        assert Counter(q for _,q,_ in raw)==Counter(q for _,q,_ in swap)
        try:normal_form(swap,domain,match)
        except JointFailure as e:
            assert e.args[0][0]=='mismatched-shared-admission'
        else:raise AssertionError('A native joint relation was inferred from its marginal reports')
        assert good[u.anchor].side_at is None and t.side_tick==5
        print('original qualified joint resource view consumed; re-pairing authentic local reports rejected')
if __name__=='__main__':check()
