"""Finite source family: all-mode score equality, revised scoped-cap separation."""
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from gate_response_binding import STRONG
from _policy_score_source import run

CELLS=tuple(product(range(2),repeat=2))  # observed booking, observed panel state
ACTIONS=tuple(product(range(2),repeat=4))
REF=(0,0,0,0)
TARGET=(0,1,0,1)
CAP=Q(3,16)
FAMILY='gate-booked-port-v1'

@dataclass(frozen=True)
class Export:
    source:tuple  # (family, generation): pinned modeled authority, not a signature
    scores:tuple
    first_booking_reference:Q|None

def install(profile,current,notice,d):
    if notice!=b'2' or profile.source!=current or profile.first_booking_reference is None:
        return None
    risk=decode(profile.scores,d,profile.first_booking_reference)
    return d if max(risk)<=CAP else None

@dataclass
class Booking:
    # Private source schedule. Controllers receive only actual cue payload
    # and observed pre-action pose, never the later appointment or outcome.
    scope:int
    paid_older_appointment:bool
    cue_lost:bool=False
    observed:int|None=None
    revision:tuple|None=None
    notice:bytes|None=None
    installed:tuple|None=None

    def cue(self, radio):
        payload=bytes([self.scope])
        tx,rx,got,*_=radio.send('0.0625','A','Private',payload,self.cue_lost)
        assert tx and bool(rx)==(not self.cue_lost)
        self.observed=got[0] if got is not None else None
        if self.revision is not None:
            _,_,missing=self.revision
            _,_,self.notice,*_=radio.send('1.25','B','Private',b'2',missing)
            assert self.notice==(None if missing else b'2')

    def serve_older(self,radio,db):
        if self.paid_older_appointment:
            earned=radio.send('7.375','A','Surface2',b'BOOK!')[2]
            assert earned==b'BOOK!'
            db.execute("insert into settlement values('booked report',?)",(earned,))

    def observe_old(self,radio,older):
        # Budget at the actual receive port, not an injected drop/output.
        _,(tx,rx,got,*_)=radio.tape[-1]
        assert tx and bool(rx)==older==(got==b'K')==(not self.paid_older_appointment)

def native(law,z,k,repeat,d,lost=False,revision=None):
    # Both models reserve two additional reports, only on histories where
    # both arms leave the later gate open. No assignment uses future outcomes.
    reserve=k==3 and (repeat==0 if law==0 else z==0)
    book=Booking(z,reserve,lost,revision=revision)
    @contextmanager
    def local(u):
        assert u in ((0,),(1,))
        if revision is None:
            book.installed=d
        elif book.observed is not None:
            prof,_,_=revision
            book.installed=install(prof,(FAMILY,law),book.notice,d)
        action=0 if book.observed is None or book.installed is None else book.installed[CELLS.index((book.observed,u[0]))]
        yield int(k in STRONG),action
    v,a,y,old=run(1,3,k//4,None,False,deploy=True,binding=local,
                  second_report=True,score_scope=book)
    assert v[0]==k//4
    if revision is not None:
        _,expect,_=revision
        assert (book.installed==d)==expect
    assert a==(0 if lost or book.installed is None else d[CELLS.index((z,v[0]))])
    assert book.observed==(None if lost else z)
    return int(y or not old)

def amounts(law,a):
    return tuple(Q(sum(native(law,z,k,r,(a,)*4) for k in range(u*4,u*4+4) for r in range(2)),32)
                 for z,u in CELLS)

def direct(law,d):
    return tuple(Q(sum(bool((k//4)^(d[2*z+k//4] and k in STRONG)) or
                          (k==3 and (r==0 if law==0 else z==0))
                      for k,r in product(range(8),range(2))),16)
                 for z in range(2))

def native_policy(law,d):
    return tuple(Q(sum(native(law,z,k,r,d) for k,r in product(range(8),range(2))),16) for z in range(2))

def pooled(m,d):
    return sum(m[d[i]][i] for i in range(4))

def capsule(m):
    return pooled(m,REF),tuple(m[1][i]-m[0][i] for i in range(4))

def decode(c,d,extra=None):
    ref,contrasts=c
    lens=tuple(sum(d[i]*contrasts[i] for i in range(2*z,2*z+2)) for z in range(2))
    if extra is None:return ref+sum(lens)
    return tuple(2*(base+shift) for base,shift in zip((extra,ref-extra),lens))

def main():
    m=tuple(tuple(amounts(law,a) for a in range(2)) for law in range(2))
    c=tuple(map(capsule,m))
    assert c[0]==c[1]
    extra=tuple(sum(table[0][:2]) for table in m)
    assert extra==(Q(9,32),Q(10,32))
    for law in range(2):
        for d in ACTIONS:
            truth=direct(law,d)
            assert decode(c[law],d,extra[law])==truth
            assert decode(c[law],d)==sum(truth)/2==pooled(m[law],d)
        for d in (REF,TARGET,(0,1,0,0),(0,0,0,1),(1,1,1,1)):
            assert native_policy(law,d)==direct(law,d)
        assert min(max(direct(law,d)) for d in ACTIONS)==(CAP,Q(1,4))[law]
        feasible=tuple(d for d in ACTIONS if max(decode(c[law],d,extra[law]))<=CAP)
        assert (TARGET in feasible)==bool(feasible)==(law==0)
        for z in range(2):
            assert native(law,z,4,0,TARGET,True)==1
        good=Export((FAMILY,law),c[law],extra[law])
        severe=(law==1)
        for profile,should,missing in (
            (good,not severe,False),
            (good,False,True),
            (Export((FAMILY,law),c[law],None),False,False),
            (Export((FAMILY,1-law),c[1-law],extra[1-law]),False,False),
        ):
            for z in range(2):
                assert native(law,z,4,0,TARGET,revision=(profile,should,missing))==int(not should)
    assert direct(0,TARGET)==(CAP,CAP)
    assert direct(1,TARGET)==(Q(1,4),Q(1,8))
    print('128 fixed-arm native runs: equal pooled scores across all 16 installed policies')
    print('320 native policy deployments agree with exact conditioned control; 4 lost cues cannot select a scoped arm')
    print('same pooled optimum 3/16; worst booking risk reaches 3/16 versus 1/4')
    print('16 native notice runs: use the current scoped statistic; reject pooled-only, stale generation, or missing notice')

if __name__=='__main__':main()
