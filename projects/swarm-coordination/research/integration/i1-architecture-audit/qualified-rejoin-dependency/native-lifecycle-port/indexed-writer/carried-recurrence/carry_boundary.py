"""Same charged source: actual delivery is not completion at its archive."""
from tempfile import TemporaryDirectory
import json
from carried_recurrence import BANK, Engine

def run(home,mode,limit):
    e=Engine(8,mode,home+'/'+mode+str(limit)+'.sqlite')
    e.audit=False
    e.pending_limit=limit
    accepted=rejected=0
    try:
        for i in range(32):
            base=9*i
            waiting=e.db.execute('select count(*) from pending').fetchone()[0]
            if limit is None or waiting<limit:
                e.exact(i,base+.0625)
                e.op(f'off {BANK}')
                e.op(f'on {BANK}')
                e.op(f'bind {BANK} Duty1')
                current=e.qualified_grant(base+2.625)
                assert e.resume(i,current,base+3.75,block_ack=True)
                accepted+=1
            else:
                # Backpressure acts before authorizing a new old effect;
                # the already owed archive traffic is not dropped.
                assert e.receive(base+3.6875,'P','Archive','SIDE','J')=='SIDE'
                rejected+=1
            assert e.receive(base+6.75,'Q','Independent','D','Far')=='D'
        reserved=e.db.execute('select job,raw from pending order by job').fetchall()
        assert len(reserved)==accepted==e.stat['unconfirmed']==e.peak_pending
        assert e.stat['settled']==0 and accepted+rejected==32
        return e.history,reserved,{"admitted":accepted,"not_admitted":rejected,
                                  "pending":len(reserved),"continued":32}
    finally:e.close()

if __name__=='__main__':
    with TemporaryDirectory() as d:
        for cap in (None,2):
            a,b=(run(d,m,cap) for m in ('stock','indexed'))
            assert a==b
            assert a[2]['pending']==(32 if cap is None else cap)
            print(json.dumps(dict(limit=cap,**a[2]),sort_keys=True))
