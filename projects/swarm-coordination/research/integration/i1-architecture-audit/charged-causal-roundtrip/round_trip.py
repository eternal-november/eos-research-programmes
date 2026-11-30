"""Measured request/grant/effect under an anchored, bounded clock law."""
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
from unittest.mock import patch
from functools import lru_cache
from dataclasses import dataclass
from itertools import product
import common_cause as cc
import handoff
import two_relays as rr
import route
R=Path(__file__).resolve().parent

@dataclass(frozen=True)
class Mode:
    fallback:bool
    offset:int
    separate:bool
    late:bool
    long:bool
    reachable:bool=True

def raw(cap,reach,m,value):
    line=check_output([str(R/'radio/round_trip'),str(cap),str(reach),*map(str,map(int,
        (m.fallback,m.separate,m.late,m.long,m.reachable))),str(m.offset),str(value)],
        text=True).split()
    side,who,got,rep,req,seen,gr,ga,allow,tx,rx=line
    assert side=='1' and rep=='3'
    assert int(req)==m.fallback
    assert int(seen)==int(gr)==int(ga)==(m.fallback and m.reachable)
    elapsed=(3051 if m.late else 2501)-2001+50
    assert int(allow)==int(ga)*(102*elapsed<=98*(1200 if m.long else 700))
    assert int(tx)==6+int(allow)
    prior=m.fallback and m.reachable and not m.separate and not m.late
    assert int(rx)==4+int(prior)+int(got!='-')<=cap
    return who,got,int(allow),int(rx)

def quote(cap,q,m,v):
    _,y,_=q[0]
    right_block=any(p[:2]==(3,y) for p in q[1:])
    assert not m.fallback or not right_block
    reach=0 if y!=1 else 4 if m.fallback else (2 if right_block else 1)
    who,got,_,_=raw(cap,reach,m,v)
    if got!='-':assert got==str(v)
    return {'P':'1','J':'0','Far':'1','-':'-'}[who],got,0,0,0

@lru_cache(None)
def predict(cap,q,m):
    turn,value,*_=quote(cap,q,m,0)
    return turn,value!='-'

def family(separate,late,long,reachable=True):
    return tuple(route.World(side,Mode(fallback,off,separate,late,long,reachable))
           for (side,fallback),off in product((("left",False),("right",False),("left",True)),(-900,1740)))

def main():
    short=700
    # Receiver local observations after the same grant can be compatible
    # with different real time since the request. The anchor must be original.
    assert 102*(501+50)<=98*short <102*(1050+50)
    with patch.object(route,'readout',predict),patch.object(rr,'offer',quote):
        for sep,late,long,cap,expected in (
            (False,False,True,5,False),(False,False,True,6,True),
            (True,False,False,5,True),(False,True,True,5,True),
            (False,True,False,5,False),(True,True,False,5,False)):
            assert bool(cc.scope(cap,False,family(sep,late,long)))==expected
        assert not cc.scope(5,False,family(True,False,True,False))
        assert not cc.scope(5,True,family(False,False,True))
        for off in (-900,1740):
            m=Mode(True,off,False,False,True)
            assert raw(5,4,m,0)==('-', '-', 1,5)
            assert raw(6,4,m,0)==('Far','0',1,6)
            m=Mode(True,off,True,False,False)
            assert raw(5,4,m,0)==('Far','0',1,5)
        with TemporaryDirectory() as t:
            n=0
            for sep,late,long,cap in ((True,False,False,5),(False,True,True,5),(False,False,True,6)):
                worlds=family(sep,late,long)
                for w,v in product(worlds,(False,True)):
                    root=Path(t)/str(n);root.mkdir()
                    assert rr.trial(root,w,worlds,cap,False,v)==4
                    n+=1
            assert n==36
    print("Causal request-to-application bound uses no absolute offset, with charged request, grant and return.")
    print("Shared physical issuer/collector account loses the exact old byte at cap five if its request is still charged.")
    print("Disjoint charged issuer or a long enough lease to let the debit expire preserves all three duties.")
    print("Short lease or missing request refutes the larger claim even though the diagnostic continues.")
if __name__=="__main__":main()
