"""Trusted local owners, scoped radio encoding, and same-history audit."""
import sqlite3,sys
from contextlib import closing
from itertools import product
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R/'inputs'))
from plant import op as plant_op

def plant(p,command,*args):return plant_op(p,command,list(map(str,args)))

OCC='brake/A/original/slot0'
DEADLINE=6
HOLD_UNTIL=6

def db(p):
    d=sqlite3.connect(p,isolation_level=None)
    d.execute("pragma synchronous=full")
    return d

def init_source(p,value,hold):
    # Actual immutable old actuator result. Further permission to settle
    # at a different owner is a separate, initially live obligation.
    with closing(db(p)) as d:
        d.executescript("""create table hist (occ text primary key,value int);
                           create table grant_now (occ text primary key, allowed int, hold_until int);""")
        d.execute("begin immediate")
        d.execute("insert into hist values(?,?)",(OCC,value))
        d.execute("insert into grant_now values(?,1,?)",(OCC,HOLD_UNTIL if hold else 0))
        d.commit()

def encode(p):
    with closing(db(p)) as d:
        d.execute("begin")
        o,v,live,hold=d.execute("select h.occ,h.value,g.allowed,g.hold_until from hist h join grant_now g using(occ)").fetchone()
        assert o==OCC and live==1 and v in (0,1)
        # The two reserved symbols certify the configured lease only
        # because this writer actually enforces that lease afterwards.
        return ('ab' if hold else 'AB')[v]

def revoke(p,source_cut):
    with closing(db(p)) as d:
        d.execute("begin immediate")
        allowed,hold=d.execute("select allowed,hold_until from grant_now where occ=?",(OCC,)).fetchone()
        assert allowed
        if source_cut<=hold:
            d.rollback()
            return False
        d.execute("update grant_now set allowed=0 where occ=?",(OCC,))
        d.commit()
        return True

def deliver(cap,reachable,code):
    raw=check_output([str(R/'radio/wire'),str(cap),str(int(reachable)),code],text=True).split()
    side,packet,rx,tx=raw
    assert side=='1' and int(tx)==1
    assert int(rx)==4+int(packet!='-')
    return packet

def install(p,lo,hi,local):
    with closing(db(p)) as d:
        d.executescript("""create table scope(occ text primary key, min_delta integer,
                           max_delta integer, hold_upper integer, expires integer);
                           create table tick(cut integer);
                           create table result(occ text primary key, value integer, upper integer);""")
        d.execute("begin immediate")
        d.execute("insert into scope values (?,?,?,?,?)",(OCC,lo,hi,HOLD_UNTIL,DEADLINE))
        d.execute("insert into tick values(?)",(local,))
        d.commit()

def receive(p,packet,weak=False):
    with closing(db(p)) as d:
        d.execute("begin immediate")
        occ,_,hi,hold,deadline=d.execute("select * from scope").fetchone()
        now=d.execute("select cut from tick").fetchone()[0]
        old=d.execute("select value,upper from result where occ=?",(occ,)).fetchone()
        if old:return ('read replay',*old)
        if packet=='-':return ('unobserved',)
        if packet not in 'ab' and not weak:return ('no reserved permission',)
        latest=now+hi
        if latest>min(hold,deadline):return ('outside qualified cut',)
        v='ab'.index(packet.lower())
        d.execute("insert into result values(?,?,?)",(occ,v,latest))
        d.commit()
        return ('applied',v,latest)

def setup_physics(root,drop):
    p=root/'plant';side=root/'side'
    assert plant(p,'start')==plant(side,'start','side')=='ready'
    a=plant(p,'apply',0,0,1,int(drop),'direct')
    read=plant(p,'observe')
    assert read==[1,0,a[0],1] # exact authorized scoped observer at the earlier source occurrence
    plant(side,'apply',0,0,1,0,'direct')
    assert plant(side,'observe')[-2:]==[0,0]
    return read[2]

def trial(root,drop,cap,contact,lease,retire,local,real_offset,offset_max):
    value=setup_physics(root,drop)
    assert value==int(drop)
    authority=root/'authority'; receiver=root/'receiver'
    assert 0<=real_offset<=offset_max
    source_cut=local+real_offset
    init_source(authority,value,lease)
    emitted=encode(authority)
    # Clock-domain ambiguity and actual intervening authority mutation are
    # inputs to this same source trace, not receiver-visible effects.
    changed=revoke(authority,source_cut) if retire else False
    assert changed==(retire and (not lease or source_cut>HOLD_UNTIL))
    packet=deliver(cap,contact,emitted)
    install(receiver,0,offset_max,local)
    done=receive(receiver,packet)
    with closing(db(authority)) as a, closing(db(receiver)) as b:
        exact=a.execute("select occ,value from hist").fetchone()
        allowed=a.execute("select allowed from grant_now").fetchone()[0]
        result=b.execute("select occ,value,upper from result").fetchone()
        if result:
            assert result[:2]==exact and allowed and source_cut<=result[2]<=DEADLINE
            # The configured clock moves after commit; this only changes future writes.
            b.execute("update tick set cut=9")
    if result:
        assert receive(receiver,'-')==('read replay',value,result[2])
    want=('unobserved' if packet=='-' else 'no reserved permission' if not lease
          else 'outside qualified cut' if local+offset_max>DEADLINE else 'applied')
    assert done[0]==want, (done,want)
    return packet,changed,done[0]

def main():
    count=0
    with TemporaryDirectory() as d:
        root=Path(d)
        for drop,cap,contact,lease,retire,(local,actual,bound) in product((False,True),(4,5),(False,True),
              (False,True),(False,True),((5,0,1),(5,1,1),(6,0,1),(6,1,1))):
            p=root/f'case-{count}';p.mkdir()
            trial(p,drop,cap,contact,lease,retire,local,actual,bound)
            count+=1
        # Same actual callback, different live remote authority. Match
        # clock and remaining receive budget. The stale-use comparator
        # commits in both and thus violates current authority in one.
        outs=[]
        for change in (False,True):
            p=root/f'twin-{int(change)}';p.mkdir()
            outs.append(trial(p,False,5,True,False,change,5,0,1))
            assert receive(p/'receiver',outs[-1][0],True)==('applied',0,6)
        assert outs==[('A',False,'no reserved permission'),('A',True,'no reserved permission')]
    assert count==128
    print("Exact scope and enforced lease fit beside the 4-byte report at the 5-byte cap.")
    print("Equal unheld callbacks can hide a remote revocation; receipt alone does not authorize settlement.")
    print("An offset that straddles expiry withholds the guarantee even when the exact byte arrives.")
    print("128 declared traces preserve the independent native report; no distributed clock guarantee.")
if __name__=="__main__":main()
