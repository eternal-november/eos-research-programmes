"""Run the unmodified installed continuation with a source-derived link supplier."""
from decimal import Decimal
from itertools import product
from routing import *
from replay import freeze,perform

RANGE2=Q(225,4)
EAST=(3,6); NORTH=(0,7); U=(2,5); V=(2,6)
ids={A:"A",B:"B",EAST:"J",NORTH:"C",U:"P",V:"Q"}
TWO={EAST,NORTH}
FOUR=TWO|{U,V}

def reaches_without(i,dropped):
    # Ignore the range limit for the negative claim.
    G=contacts(i)
    have={B};todo=deque(have)
    while todo:
        a=todo.popleft()
        for b in G[a]:
            if b!=dropped and b not in have:
                have.add(b);todo.append(b)
    return have

def ranges_connected(p,a,b):
    """Apply same-history source law to the packet's actual endpoints."""
    scene=walls+tuple(map(panel,sorted(p.installed)))
    return sep2(a,b)<=RANGE2 and not block(a,b,scene,Q(0))

def supplier(installed,preloaded=None,north_reserve=False,north_dark=False):
    def cue(p,send,wire):
        actual_ix=wire[0]-0x30  # B's qualified local panel ray, not hidden i.
        t=Decimal("1.0625")
        # The older authorized incumbent has a separate source relation;
        # this test concerns the geometric B-to-A cue routes only.
        if preloaded is not None:
            assert preloaded in installed
            assert send(str(t),"Private",ids[preloaded],b"OLDCUE")[2]==b"OLDCUE"
            t+=Decimal(".03125")
        direct=send(str(t),"B","A",wire,not ranges_connected(p,B,A))
        assert direct[:3]==(1,0,None)
        t+=Decimal(".03125")
        # Reserve two windows prospectively; do not let B act on unseen
        # downstream acceptance. Each relay forwards only a local callback.
        plans=(((B,EAST,A),(B,U,V,A)) if actual_ix==0 else ((B,NORTH,A),))
        results=[]
        jobs=[(q,False) for q in plans]
        if actual_ix==1 and north_reserve:
            jobs.append(((B,NORTH,A),True))
        for plan,reserve in jobs:
            token=wire
            endpoint=lambda x: "Base" if reserve and x==NORTH else ids[x]
            for a,b in zip(plan,plan[1:]):
                t+=Decimal(".03125")
                if token is None or any(x not in installed|{A,B} for x in (a,b)):
                    token=None;continue
                off=(not ranges_connected(p,a,b)) or (north_dark and NORTH in (a,b))
                row=send(str(t),endpoint(a),endpoint(b),token,off)
                assert row[0]==1
                token=row[2]
            if token is not None:
                assert token==wire
                results.append(token)
        # Receiver selected only actual verified callbacks; duplicate equal
        # cue does not create another decision. Radio charges still real.
        assert t<Decimal("1.5")
        return results[0] if results else None
    return cue

def main():
    assert A in reaches_without(0,EAST)
    assert A not in reaches_without(1,NORTH)
    assert reaches_without(1,NORTH)=={(1,7),(2,7),(3,7)}
    assert len(design(RANGE2,2)[1])==len(design(RANGE2,2)[2])==1
    assert all(len(attainable(i,RANGE2,2))==1 for i in range(2))
    assert set(design(RANGE2,2)[1]).isdisjoint(design(RANGE2,2)[2])
    im=freeze()
    total=0
    for i,second in product(range(2),(False,True)):
        role=EAST if i==0 else NORTH
        arms=(("east only",{EAST},None,i==0),
              ("north only",{NORTH},None,i==1),
              ("two installed",TWO,None,True),
              ("two, active bank full",TWO,role,False),
              ("four installed",FOUR,None,True),
              ("four, active bank full",FOUR,role,i==0))
        arms=tuple((label,sites,debit,expected,False,False) for label,sites,debit,expected in arms)
        if i==1:
            arms+=(
                ("north separate reserve, old bank full",TWO,NORTH,True,True,False),
                ("north separate reserve, site lost",TWO,NORTH,False,True,True))
        for label,sites,debit,expected,reserve,dark in arms:
            status,p,e=perform(im,i,second,"ideal-LOS",cue_provider=supplier(sites,debit,reserve,dark))
            assert (status=="complete")==expected and (e[1] is not None)==expected
            assert p.marked_custody==expected
            packets=[row for row in p.ledger if row[0]=="radio"]
            assert len([r for r in packets if r[2]=="Side" and r[8]=="47"])==1
            assert len([r for r in packets if r[3]=="Surface2" and r[8]==p.inspection.hex()])==int(expected)
            if debit is not None and not dark:
                charged=[r for r in packets if r[3]==ids[debit] and r[2]=="B"]
                assert len(charged)==1 and charged[0][5:]==(False,1,0,None,2,6)
            if reserve:
                row=[r for r in packets if r[3]=="Base"]
                assert len(row)==1 and row[0][6]==1 and row[0][7]==int(not dark)
            print(i,int(second),label,status,"movement cuts",p.t)
            total+=1
    print("geometry-bound native paths",total)
if __name__=="__main__":main()
