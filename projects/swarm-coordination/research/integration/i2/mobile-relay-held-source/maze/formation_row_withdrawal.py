"""Typed cutoff queries under named monotone pre-dispatch deletions."""
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations,product
import sqlite3
from formation_uniform_release import EARLY,MID,leg,p,HIDDEN,GUARD,observed,Radio,tap
from formation_retained_overlap import direct

TOP=Q(31,16)
CUTS=(Q(21,8),Q(11,4))
LIMIT=Q(23,8)
LEGAL=tuple(CUTS)
BUDGET=1
FID='surface-2/native/qualified'

@dataclass(frozen=True)
class Archive:
    scope:str
    captured:int
    entries:tuple

def retain(rows,k,gen=2):
    return Archive(FID,gen,tuple((r,summary(frozenset(i for i,q in rows.items()
                                                            if q>=r-Q(3,4)),k))
                                    for r in CUTS))

def summary(blockers,k):return blockers if len(blockers)<=k else None

def evaluate(record,noticed,deadline):
    # Legal notice is an authenticated complete cumulative set, at most k.
    if record.scope!=FID or len(noticed)>BUDGET:return None
    return next((r for r,blocks in record.entries if blocks is not None and blocks<=noticed and
                 r+Q(1,4)<=deadline and leg(HIDDEN,r) and observed(p(r-GUARD),HIDDEN)),None)

def direct_retained(record,notice,deadline):
    # Same inputs; ordinary direct test for an unwithdrawn blocker.
    valid=[]
    for r,blocks in record.entries:
        if blocks is None or any(i not in notice for i in blocks):continue
        if 32*r+8<=32*deadline and direct(HIDDEN,r) and observed(p(r-GUARD),HIDDEN):valid.append(r)
    return min(valid,default=None)

def future_tests(n,k):
    ids=range(n);S=[frozenset(x) for i in range(n+1) for x in combinations(ids,i)]
    D=[x for x in S if len(x)<=k]
    equivalence={}
    for B in S:
        sig=tuple(B<=d for d in D)
        z=summary(B,k)
        assert z not in equivalence or equivalence[z]==sig
        equivalence[z]=sig
    assert len(set(equivalence.values()))==len(D)+int(n>k)
    return len(S)*len(D)

def save_source(db,rows):
    db.executescript("""
       create table state(gen int, cutoff int, held int);
       insert into state values(2,1,0);
       create table allowed(id text primary key, ticks int);
       create table deleted(id text primary key);
       create trigger pin_drop before delete on allowed when (select held from state)
       begin select raise(abort,'source held');end;
       create trigger pin_insert before insert on allowed when (select held from state)
       begin select raise(abort,'source held');end;
       create trigger pin_replace before update on allowed when (select held from state)
       begin select raise(abort,'source held');end;
    """)
    db.executemany('insert into allowed values (?,?)',((i,int(32*q)) for i,q in rows.items()))
    db.commit()

def actual_delete(db,name):
    with db:
        assert db.execute('select cutoff,held from state').fetchone()==(1,0)
        assert db.execute('delete from allowed where id=?',(name,)).rowcount==1
        db.execute('insert into deleted values(?)',(name,))
        db.execute('update state set gen=3,cutoff=0')

def run(survivor,change,notice,deadline):
    original={'high':TOP,'low':survivor}
    with TemporaryDirectory() as t,sqlite3.connect(Path(t)/'source.db') as own:
        save_source(own,original)
        rows={i:Q(k,32) for i,k in own.execute('select id,ticks from allowed')}
        retained=retain(rows,BUDGET)
        if change:actual_delete(own,'high')
        generation,=own.execute('select gen from state').fetchone()
        own.execute('update state set held=1')
        assert own.execute('select count(*) from deleted').fetchone()==(int(change),)
        tid,q=own.execute('select id,ticks from allowed order by ticks desc limit 1').fetchone()
        q=Q(q,32)
        radio=Radio(5)
        try:
            frame=bytes([generation]) if change and notice!='stale' else bytes([retained.captured])
            seen=radio.send('.5','Surface2','Side',frame,notice=='lost')[2]
            # In this bounded source configuration 3 is the agreed
            # receiver-authenticated complete withdrawal of the named row.
            dropped=frozenset(('high',)) if seen==bytes([retained.captured+1]) else frozenset()
            r=evaluate(retained,dropped,deadline)
            assert r==direct_retained(retained,dropped,deadline)
            s=r or Q(11,4)
            assert radio.send(tap(q),'C','Surface2',b'PP')[2]==b'PP'
            dz=observed(p(s-GUARD),HIDDEN)
            bridge=('A','B')[min(dz)]
            assert radio.send(tap(s-GUARD),'P',bridge,b'2')[2]==b'2'
            assert radio.send(tap(s),bridge,'Side',b'2')[2]==b'2'
            if r is not None:
                assert r+Q(1,4)-q>1 and leg(HIDDEN,r)
                assert radio.send(tap(r+Q(1,4)),'Side','Surface2',b'DUTY')[2]==b'DUTY'
            else:assert leg(HIDDEN,None)
            assert radio.send('8.25','P','A',b'S')[2]==b'S'
            assert radio.send('8.75','A','Surface2',b'S')[2]==b'S'
            return r
        finally:radio.close()

def main():
    cases=sum(future_tests(n,k) for n in range(8) for k in range(n+1))
    n=0
    for row,ch,msg,limit in product((EARLY,MID),(0,1),('current','lost','stale'),(LIMIT,Q(3))):
        a=run(row,ch,msg,limit)
        held=ch and msg=='current' and row==EARLY
        assert a==(Q(21,8) if held else Q(11,4) if limit==3 else None)
        n+=1
    print(cases,'finite capture/deletion tests; exact blocker classes and overflow')
    print(n,'native witnesses: same old maximum and same deletion do not determine the earlier release')
    print('same held-archive direct comparison agrees; no raw maximum or independent-I1 claim')
if __name__=='__main__':main()
