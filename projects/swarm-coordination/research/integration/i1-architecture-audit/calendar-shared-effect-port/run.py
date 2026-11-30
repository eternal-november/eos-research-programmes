from adapter import port,reflected,QualificationError,live_using_port
import live
from itertools import product
from collections import Counter
import verify
from pathlib import Path
from tempfile import TemporaryDirectory
from writers import db,init_supplier
from compose import compare

def amend_using_port(s,slots):
    # Existing #1114 tests call this adapter at the real amendment entry.
    bound=port(s,slots)
    old=s.execute('select old_possible from supplier').fetchone()[0]
    result,action,why=bound.run(None,2)
    _,rows=compare((3,4) if old else (3,),slots)
    return action,rows

def transports():
    with TemporaryDirectory() as t:
        root=Path(t)
        s=db(root/'transport')
        init_supplier(s)
        # Qualified old bound: offset was in 0..1. New source allows 2.
        a=port(s,(6,7),(0,1))
        saved=a.plan(a.current_context(2),2)
        assert saved.action==7
        b=port(s,(6,7))
        result,action,why=b.run(saved,2)
        assert (result,action,why)==(6,6,((4,2),'unlawful'))
        assert verify.physical(4,2,7)==(9,None)
        # If the exact slot was required, preserve incumbent and refuse.
        c=port(s,(7,))
        assert c.run(saved,2)[0:2]==(6,None)
        # Pure refinement: discarding impossible rows doesn't invalidate
        # a good policy. Carry prioritizes admissibility, not new optimum.
        b=port(s,(6,7))
        carry=b.plan(b.current_context(2),2)
        assert carry.action==6
        result,action,why=a.run(carry,2)
        assert (result,action,why)==(6,6,None)
        assert a.plan(a.current_context(2),2).action==7
    print('Source change repairs stale plan; pure refinement carries safe prior preference.')

if __name__=='__main__':
    transports()
    verify.amend=amend_using_port
    verify.main()

    counts=Counter()
    # Pin pre-existing source capture and the independent timing/motion
    # checks. Only the amendment decision/write is replaced by the port.
    live.upgrade_after_entry=live_using_port
    for offset,evidence in product(range(3),('present','lost','stale')):
        with TemporaryDirectory() as t:
            counts[live.run(Path(t)/'supplier.db',offset,evidence)]+=1
    assert counts=={6:7,7:2}
    print('Same effect port for actual portal arrival, 9 original cases preserved.')
