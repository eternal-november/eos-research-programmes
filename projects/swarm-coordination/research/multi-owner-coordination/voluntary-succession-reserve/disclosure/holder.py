"""The old writer's own option exercise and mutually exclusive retirement."""
import sys,json,os
from pathlib import Path
HERE=Path(__file__).resolve().parent
BASE=Path(sys.argv[1]).resolve()
sys.path[:0]=[str(HERE),str(BASE/'held')]
from machine import Brake,Cave,Resource,OLD as OLD_OPERATOR
from protocol import FEE,OLD,NEW,pack,quote,grant
role=sys.argv[2]
effort=int(sys.argv[3])
provider=Cave() if role=='old' else Brake()
ledger=Path('physical.sqlite')
if ledger.exists():
    # Restore this source handle, not a new claim or a fresh plant.
    m=Resource.__new__(Resource)
    m.file,m.p,m.key=ledger,provider,(provider.source,12,1)
    with m.tx() as c:
        assert c.execute('select count(*) from claim').fetchone()==(1,)
        assert c.execute('select count(*) from choice').fetchone()[0]<=1
else:
    m=Resource(ledger,provider)
    with m.tx() as c:
        c.execute('create table choice(disposition text not null, value int not null, proof text)')
def perform():
    r=m.issue(40,OLD_OPERATOR)
    return r.wire().hex() if r else None

def choose(issuer,sink,raw):
    # Model assumes trusted endpoint provenance from the actual local
    # delivered receiver. The simulated ledger cannot choose for the holder.
    b=0
    if (issuer,sink)==('J','C'):
        b=next((pay for pay in range(1,10) if raw==quote(pay)),0)
    with m.tx() as c:
        prior=c.execute('select exact from claim').fetchone()[0]
        records=c.execute('select disposition,proof from choice').fetchone()
        if prior is not None:
            return 'performed',bytes(prior).hex()
        if records is not None:
            return tuple(records)
        if b>max(0,FEE-effort):
            answer=pack(4,OLD,b)
            # The old effect and consent retirement share the writer's
            # economic-scope and effect-authority state. No remote read
            # can by itself convert a receivable from use to retirement.
            c.execute('update claim set holder=0,epoch=1,can_apply=0,proposed=null')
            c.execute('insert into choice values ("retired",?,?)',(b,answer))
            return 'retired',answer
    p=perform()
    assert p
    return 'performed',p

def command(msg):
    op,*args=msg
    if op=='disclose' and role=='old':
        policy,cap=args
        option=FEE-effort
        need=max(0,option)+1
        # The outcome of the planned transport event is not an input.
        # No ability to produce a false low or high quote: only silence
        # vs a source-issued exact binding need for this occurrence.
        shown=need if cap>=need+FEE else option
        silent=5 if policy=='fallback' and cap>=9 else option
        return pack(0x62,OLD,need) if shown>=silent and shown>option else None
    if op=='earlier-effect' and role in ('old','diagnostic'):
        return perform()
    if op in ('choose','choose-crash') and role=='old':
        z=choose(*args)
        if op=='choose-crash':
            # The physical authorization/record transaction has really
            # completed. This process exits before its caller sees a reply.
            os._exit(61)
        return z
    if op=='entrant-effect' and role=='new':
        return perform() if args==['J','B',grant()] and FEE>effort else None
    if op=='audit':
        phy,recs=m.read()
        with m.tx() as c: choices=c.execute('select * from choice').fetchall()
        return [phy,[(t,w,bytes(r).hex(),h) for t,w,r,h in recs],choices]
    raise ValueError('unrecognized local operation')
for line in sys.stdin:
    print(json.dumps(command(json.loads(line))),flush=True)
