"""Civil simulated owner projection and gate settlement with a live scope."""
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import product
import sqlite3
from paired_gate_response import run
from gate_response_bridge import joint_mass,value

STAT=('pre','flips','post')
STEWARD={'pre':'precursor','flips':'response','post':'terminal'}
SUBJECT=('finite-design-eight','pre-active-untreated','actual-current-arm')
MASS={k:Q(1,8) for k in range(8)}
WEAK=frozenset((0,4))
STRONG=frozenset((0,1,2,4,5,6))
SKEWED=frozenset((0,1,2,6))

@dataclass(frozen=True)
class Evidence:
    key:int
    frame:tuple
    source:str
    stat:str
    numerator:int
    count:int

def projections(u,m):
    return u,m,u^m

class ActuatorOwner:
    # Within this simulated owner the registry is the sole writer of the
    # authoritative program. Certificates do not authenticate an external
    # misbehaving owner or measure an unknown physical law.
    def __init__(self,path):
        self.db=sqlite3.connect(path)
        self.db.executescript("""
            create table active(g integer not null);
            insert into active values(0);
            create table cohorts(k integer primary key, u integer not null);
            create table plant(g integer, k integer, m integer,
                primary key(g,k), check(m in (0,1)));
            create table receipt(id integer primary key, g integer, source text,
                q text, num integer, n integer, supersedes integer);
        """)
        self.db.executemany('insert into cohorts values(?,?)',((k,k//4) for k in MASS))
        self.install(1,STRONG)
        self.reads=Counter()
    def close(self):self.db.close()
    def active(self):return self.db.execute('select g from active').fetchone()[0]
    def frame(self,g):
        return (*SUBJECT,g)
    def install(self,g,prog):
        assert self.active()<g and prog<=MASS.keys()
        with self.db:
            self.db.executemany('insert into plant values(?,?,?)',((g,k,int(k in prog)) for k in MASS))
            self.db.execute('update active set g=?',(g,))
    def store(self,g,stat,num,n,prior=None):
        return Evidence(self.db.execute('insert into receipt(g,source,q,num,n,supersedes) values (?,?,?,?,?,?)',
                       (g,STEWARD[stat],stat,num,n,prior)).lastrowid,
                       self.frame(g),STEWARD[stat],stat,num,n)
    def recognized(self,e,g):
        if e.frame!=self.frame(g) or e.stat not in STAT or e.source!=STEWARD[e.stat]:return False
        r=self.db.execute('select g,source,q,num,n from receipt where id=?',(e.key,)).fetchone()
        return r==(g,e.source,e.stat,e.numerator,e.count)
    def events(self,g):
        return self.db.execute('select k,u,m from plant join cohorts using(k) where g=? order by k',(g,)).fetchall()
    def read(self,stat):
        at=STAT.index(stat)
        with self.db:
            g=self.active(); rows=self.events(g)
            assert {k for k,_,_ in rows}==MASS.keys()
            self.reads['new scalar']+=1
            return self.store(g,stat,sum(projections(u,m)[at] for _,u,m in rows),len(rows))
    def unchanged(self,evidence,expected_changed):
        # Validate the claimed changed set against actual old/new installed
        # program rows. The importer only receives the promoted receipts.
        self.db.execute('begin immediate')
        try:
            g=self.active()
            old={e.frame[-1] for e in evidence}
            if len(old)!=1:return ()
            old,=old
            if not all(self.recognized(e,old) for e in evidence):return ()
            rows=self.db.execute("""
               select k,c.u,o.m,n.m from plant o join plant n using(k)
               join cohorts c using(k) where o.g=? and n.g=? and o.m<>n.m
               order by k
            """,(old,g)).fetchall()
            if {row[0] for row in rows}!=set(expected_changed):return ()
            self.reads['compared changed rows']+=len(rows)
            out=[]
            for e in evidence:
                idx=STAT.index(e.stat)
                change=sum(projections(u,b)[idx]-projections(u,a)[idx] for _,u,a,b in rows)
                if not change:
                    out.append(self.store(g,e.stat,e.numerator,e.count,e.key))
            return tuple(out)
        finally:self.db.commit()
    def decision(self,evidence,g):
        if len(evidence)!=3 or {e.stat for e in evidence}!=set(STAT):return None
        if not all(self.recognized(e,g) for e in evidence):return None
        table={e.stat:Q(e.numerator,e.count) for e in evidence}
        b=joint_mass(*(table[s] for s in STAT))
        if b is None:return None
        base,target=value(table['pre'],b)
        return target<base
    @contextmanager
    def effect(self,k,seen,evidence):
        self.db.execute('begin immediate')
        try:
            g=self.active()
            u,m=self.db.execute('select u,m from plant join cohorts using(k) where g=? and k=?',(g,k)).fetchone()
            assert seen==(u,) # observed qualified precursor, not an injected condition
            chosen=self.decision(evidence,g)
            yield m, chosen is True and seen==(1,)
        finally:self.db.commit()

def execute(actor,evidence,deploy=True):
    chosen=[]
    for k in MASS:
        r=run(1,3,k//4,None,False,deploy=deploy,binding=lambda seen:actor.effect(k,seen,evidence))
        chosen.append(r)
    return chosen

def direct(actor):
    # Strong direct, same complete current owner support, no fusion.
    rows=actor.events(actor.active())
    losses=[]
    for arm in (False,True):
        p=Q(sum(u for _,u,_ in rows),len(rows))
        b=Q(sum(u&m for _,u,m in rows),len(rows))
        v=value(p,b)[arm]
        losses.append((v,arm))
    return min(losses)

def check(a,k,expected):
    raw=execute(a,k);opt=direct(a);g=a.active()
    assert a.decision(k,g) is expected
    assert [bool(dose) for (_,dose,_) in raw]==[bool(i//4) and expected is True for i in MASS]
    inferred=sum(Q(result)+Q(dose,4) for _,dose,result in raw)/len(raw)+(Q(1,16) if expected else 0)
    if expected is not None:assert (inferred,expected)==opt
    return inferred

def main():
    with TemporaryDirectory() as temp:
        a=ActuatorOwner(Path(temp)/'certs.db')
        try:
            old=tuple(a.read(s) for s in STAT)
            assert check(a,old,True)==Q(5,16)
            # Scope is altered after preparation of the decision. The same
            # actor, cohort and route remain fixed; this is not a lost packet.
            a.install(2,WEAK)
            assert check(a,old,None)==Q(1,2)
            current_pre=a.read('pre');current_post=a.read('post')
            by,=tuple(a.read(s) for s in ('flips',))
            assert joint_mass(Q(current_pre.numerator,8),Q(old[1].numerator,8),Q(current_post.numerator,8))==Q(3,8)
            assert check(a,(current_pre,old[1],current_post),None)==Q(1,2)
            # Same live plant, negative control: use the misleading prepared
            # target action without the required source decision check.
            false=[run(1,3,u,m,'targeted',deploy=True) for _,u,m in a.events(a.active())]
            unchecked_loss=sum(Q(result)+Q(dose,4) for _,dose,result in false)/len(false)+Q(1,16)
            assert unchecked_loss==Q(9,16)>direct(a)[0]
            assert a.unchanged(old,(1,2,5))==()  # omitted actual changed key rejects entire assertion
            carried=a.unchanged(old,(1,2,5,6))
            assert tuple(e.stat for e in carried)==('pre','post')
            assert a.reads['compared changed rows']==4
            assert check(a,(*carried,by),False)==Q(1,2)
            # Adverse asymmetric edit invalidates the post marginal also.
            a.install(3,SKEWED)
            surviving=a.unchanged((*carried,by),(1,2,4,6))
            assert tuple(e.stat for e in surviving)==('pre',)
            joint=(*surviving,a.read('flips'),a.read('post'))
            assert check(a,joint,False)==Q(1,2)
            a.install(4,STRONG)
            # Old legitimate evidence even if value is unchanged needs
            # actual certification of its continuity to a new generation.
            assert check(a,old,None)==Q(1,2)
            assert check(a,tuple(a.read(s) for s in STAT),True)==Q(5,16)
        finally:a.close()
    print('56 guarded and eight stale-rule control deployments: current source, stale and cross-source fits, sparse and asymmetric amendment')
    print('complete source delta carries only invariant scalar projections; false incomplete delta rejected')
    print('matched direct policy ties; accepted actions retain the older survey, maintenance and diagnostic where feasible')
if __name__=='__main__':main()
