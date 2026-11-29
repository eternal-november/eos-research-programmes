from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
from physical import Actuator,stable_port
from observed_idle import HistoryPort,ObservedActuator
from qualified_receipts import Unqualified
from checked_source import INTERFACE
from coordinator import plant
from brake import step
from native import State

def probe(folder,grip,crash,changed,arm):
    source=(ObservedActuator if arm else Actuator)(folder,crash)
    port=HistoryPort(source) if arm else stable_port(source,(INTERFACE,))
    if arm:source.history=port
    first,_,_=port.run(None,1)
    assert first and first.action==1
    source.change(grip,'late')
    if arm:
        try:port.replay_idle()
        except Unqualified:pass
        else:raise AssertionError('no applied idle yet')
    refused,_,why=port.run(first,2)
    assert refused is None and why==('view-change-invalidates-branches',)
    assert source.paid
    if arm:
        observed=port.marked
        assert port.last_read is not None
        # Replace only the observer, not the simulation, source, or chosen
        # latent branch. A new observer gets the same persisted prefix.
        replacement=HistoryPort(source)
        assert replacement.replay_idle()==observed
        assert replacement.replay_idle()==observed
        port=replacement
    else:
        source.keep_clock_moving(2)
    source.change((grip if changed else 3),'late')
    native,rows=plant(source.p,'evaluate')
    # Independent full-history oracle for this check. The runtime observer
    # has no access to this ledger or its physical gap.
    z=(2,2,0)
    for idx,gen,act,erase in rows:z=step(z,act,bool(erase),True)
    assert z==tuple(native[:3])
    assert [(r[0],r[2]) for r in rows]==[(0,1),(1,0)]
    ctx=port.current_context(3)
    if not arm:
        assert not ctx.belief
    elif not changed:
        expected={State(3,z,which,False,True) for which in (1,2)}
        assert ctx.belief==expected
        assert port.plan(ctx,3) is None # three brake pulses are owed, only two slots remain
    else:
        assert not ctx.belief # source authority is beyond registered raw model
        assert port.marked==frozenset((State(3,z,which,False,True),False) for which in (1,2))
    return (native,rows,source.paid,len(ctx.belief))

with TemporaryDirectory() as d:
    for i,(grip,crash,changed) in enumerate(product((1,2),(False,True),(False,True))):
        paths=[Path(d)/f'{i}-{j}' for j in range(2)]
        for p in paths:p.mkdir()
        old,new=(probe(p,grip,crash,changed,j) for j,p in enumerate(paths))
        assert old[:3]==new[:3]
        print(grip,crash,changed,*[x[-1] for x in (old,new)])
