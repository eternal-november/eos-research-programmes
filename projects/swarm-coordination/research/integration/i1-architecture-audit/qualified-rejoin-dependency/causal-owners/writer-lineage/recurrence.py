"""Authored repeated ownership changes: bound receiver records, not archives."""
from itertools import permutations
from lineage_index import R,View,BASE
from compact import Ranked,Compact

def events(n):
    before=BASE["O"][1]
    own="A";seq=0;prior=None;swhere=BASE["S"][1];s0=None
    for t in range(1,n+1):
        next=f"successor-{t}"
        last=2*t-2
        res="J" if t%2 else "Far"
        seal=R(own,seq+1,"O",before,before,(prior,) if prior else (),prior,"seal",next)
        move=R(next,1,"O",before,res,(seal.tag,),seal.tag,"take","")
        joined="Far" if t%3==1 else "J"
        s=R("B",t,"S",swhere,joined,((s0,) if s0 else ())+(move.tag,),s0,"rejoin","")
        yield (Ranked(seal,last+1,(("O",last),) if last else ()),
               Ranked(move,last+2,(("O",last+1),)),
               Ranked(s,t,((("S",t-1),) if t>1 else ())+(("O",last+2),)))
        before,own,seq,prior,swhere,s0=res,next,1,move.tag,joined,s.tag

def check(n):
    horizon=[]
    for order in permutations(range(3)):
        compact=Compact(budget=2);old=View()
        for batch in events(n):
            for u in order:
                assert compact.add(batch[u]) is None
                old.restore(batch[u].raw)
                assert compact.state==old.rows and len(compact.pending)==len(old.left)<=2
            assert compact.add(batch[0])=="historical only"
            assert not compact.pending and not compact.block
            assert len(compact.state)==len(compact.latest)==3
        assert len(old.records)==3*n and set(compact.latest)=={"O","S","I"}
        assert len(old.head)==n+2
        horizon.append(compact.state)
    assert all(x==horizon[0] for x in horizon)
    return horizon

if __name__=="__main__":
    for n in (1,10,768):check(n)
    print("All six arrival orders through 768 authored writer rotations agree with the full named history view.")
    print("Three live keys plus a two-pending-event window suffice for topology; historical event payloads are not retained.")
    print("Watermark counters, external authentication and source audit storage are separate costs.")
