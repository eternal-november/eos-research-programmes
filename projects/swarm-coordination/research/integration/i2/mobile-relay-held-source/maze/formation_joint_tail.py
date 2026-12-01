"""One pre-capture weighted window boundary, not independent per-owner bounds."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from formation_custody_join import CUTS,optical,observed,p,GUARD,Radio,HIDDEN,leg
from formation_retained_overlap import direct
import sqlite3
E1,E2,L1,L2=(Q(3,2),Q(13,8),Q(9,4),Q(19,8))
STAGGER=((E1,L2),(L1,E2))
BOTH=(L1,L2)
DUTY=Q(3)
TICK=32
SIZE=5

def stamp(t):return str(float(t))

def critical(arrivals,h):
    assert h>=0
    mass=0
    for x,w in sorted(arrivals,reverse=True):
        assert w>0
        mass+=w
        if mass>h:return x
    return None

def threshold(histories,h):
    return max((x for prior in histories if (x:=critical(prior,h)) is not None),default=None)

def allows(c,d):
    return c is None or c<d-1

@dataclass(frozen=True)
class Tail:
    gen:int
    h:int
    after:Q|None

def setup(db):
    db.executescript("""
      create table owner(gen int, lock int);
      insert into owner values(2,0);
      create table admitted(gen int,t1 int,t2 int,primary key(gen,t1,t2));
      create table received(reporter text primary key,t int,amount int);
      create trigger keep_authority before update of gen on owner when old.lock
      begin select raise(abort,'scope held');end;
      create trigger keep_insert before insert on admitted when (select lock from owner)
      begin select raise(abort,'scope held');end;
      create trigger keep_delete before delete on admitted when (select lock from owner)
      begin select raise(abort,'scope held');end;
      create trigger keep_replace before update on admitted when (select lock from owner)
      begin select raise(abort,'scope held');end;
    """)
    install(db,2,STAGGER)

def install(db,g,support):
    with db:
        db.execute('update owner set gen=?',(g,))
        db.executemany('insert into admitted values(?,?,?)',
                       ((g,int(a*TICK),int(b*TICK)) for a,b in support))

def support(db):
    g,=db.execute('select gen from owner').fetchone()
    return g,tuple((Q(a,TICK),Q(b,TICK)) for a,b in db.execute('select t1,t2 from admitted where gen=?',(g,)))

def qualify(db,h):
    g,pairs=support(db)
    return Tail(g,h,threshold((tuple((v,1) for v in q) for q in pairs),h))

def bind(db,record,size):
    db.execute('begin immediate')
    try:
        return (size<=SIZE and record.h==SIZE-size and record==qualify(db,record.h)
                and db.execute('update owner set lock=1').rowcount==1)
    finally:db.commit()

def comp(record,deadline):
    return next((r for r in CUTS if optical(r) and r+Q(1,4)<=deadline
                 and allows(record.after,r+Q(1,4))),None)

def direct_bound(record,size):
    # Runtime control gets the identical qualified scalar, not the source
    # histories. It represents the certificate as a virtual capacity event.
    phantom=() if record.after is None else ((record.after,record.h+1),)
    return next((r for r in CUTS if direct(HIDDEN,r) and observed(p(r-GUARD),HIDDEN)
                 and r+Q(1,4)<=DUTY and
                 size+sum(w for t,w in phantom if t>=r-Q(3,4))<=SIZE),None)

def reference(routes,size):
    return next((r for r in CUTS if direct(HIDDEN,r) and observed(p(r-GUARD),HIDDEN)
                 and r+Q(1,4)<=DUTY and all(
                     size+sum(t>=r-Q(3,4) for t in earlier)<=SIZE for earlier in routes)),None)

def replay(mode,q,size):
    with TemporaryDirectory() as d,sqlite3.connect(Path(d)/'surface.db') as db:
        setup(db)
        token=qualify(db,1)
        if mode in ('stale','updated'):install(db,3,(*STAGGER,BOTH))
        if mode=='updated' or mode=='resized-current':token=qualify(db,SIZE-size)
        current,rows=support(db)
        h=SIZE-size
        assert q in rows
        assert comp(qualify(db,h),DUTY)==reference(rows,size)
        ok=bind(db,token,size)
        if ok:
            try:install(db,4,(*STAGGER,BOTH))
            except sqlite3.IntegrityError:pass
            else:raise AssertionError('changed source crossed certified hold')
        depart=comp(token,DUTY) if ok else None
        assert depart==(direct_bound(token,size) if ok else None)
        r=depart or CUTS[-1]
        with sqlite3.connect(Path(d)/'support.db') as holder:
            holder.executescript('create table due(support int,d int,survey int);insert into due values(1,1,1);')
            radio=Radio(5)
            try:
                for t,sym in sorted(zip(q,('C','B'))):
                    assert radio.send(stamp(t),sym,'Surface2',b'X')[2]==b'X'
                    db.execute('insert into received values(?,?,1)',(sym,int(t*TICK)))
                # Exact prior slots are owned and stored at the receiver. No
                # prior timestamp, ACK or actual schedule reaches the controller.
                bridge=('A','B')[min(observed(p(r-GUARD),HIDDEN))]
                assert radio.send(stamp(r-GUARD),'P',bridge,b'2')[2]==b'2'
                assert radio.send(stamp(r),bridge,'Side',b'2')[2]==b'2'
                if depart is not None:
                    assert leg(HIDDEN,depart)
                    assert radio.send(stamp(r+Q(1,4)),'Side','Surface2',b'D'*size)[2]==b'D'*size
                    holder.execute('update due set support=0,d=0')
                else:assert leg(HIDDEN,None)
                assert radio.send('8.25','P','A',b'S')[2]==b'S'
                assert radio.send('8.75','A','Surface2',b'S')[2]==b'S'
                holder.execute('update due set survey=0')
                assert db.execute('select count(*) from received').fetchone()==(2,)
                assert holder.execute('select * from due').fetchone()==((0,0,0) if depart is not None else (1,1,0))
                return depart
            finally:radio.close()

def controls():
    n=0
    for times,weights in product(product(range(4),repeat=3),product(range(1,4),repeat=3)):
        points=tuple(zip(times,weights))
        for h,d in product(range(8),range(4,8)):
            # All prior times are before d.
            assert allows(critical(points,h),d)==(sum(w for t,w in points if t>=d-1)<=h)
            n+=1
    return n

def main():
    c=controls()
    cases=0
    for q in STAGGER:
        assert replay('current',q,4)==Q(21,8)
        assert replay('resized-stale',q,5) is None
        assert replay('resized-current',q,5) is None
        cases+=3
    for q in (*STAGGER,BOTH):
        assert replay('stale',q,4) is None
        assert replay('updated',q,4) is None
        cases+=2
    cart=tuple(product((E1,L1),(E2,L2)))
    assert reference(cart,4) is None
    assert [set(row[i] for row in STAGGER) for i in (0,1)]==[set(row[i] for row in (*STAGGER,BOTH)) for i in (0,1)]
    print(c,'exact weighted tail checks against direct summed windows')
    print(cases,'native cases; same marginal slots, changed joint support and obligation size')
    print('staggered scope earns the common optical release; using independent maxima cannot recover it')
if __name__=='__main__':main()
