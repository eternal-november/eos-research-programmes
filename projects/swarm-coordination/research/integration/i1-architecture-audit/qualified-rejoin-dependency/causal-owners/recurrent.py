"""Exact controlled recurrence; does not assert an observed network rate."""
from itertools import permutations
from incremental import Event,START,Index,whole

def periods(n):
    old_o,old_s=START["O"],START["S"]
    for i in range(n):
        src=("J" if i%2==0 else "P")
        tgt=("J" if i%3==0 else "Far")
        a=Event("A",i+1,"O",old_o,src,(("A",i),) if i else ())
        split=Event("B",2*i+1,"S",old_s,"",(("B",2*i),) if i else ())
        join=Event("B",2*i+2,"S","",tgt,(("B",2*i+1),("A",i+1)))
        old_o,old_s=src,tgt
        yield (a,split,join)

def measure(n,delay):
    ix=Index(retire=True,budget=2)
    never=Index()
    scanned=0
    frontier=set()
    for i,events in enumerate(periods(n)):
        # A plan's prior scope is preserved at the boundary, not inferred
        # from current delivery order. The owner model issues this batch.
        ed=[]
        before=dict(ix.forward)
        for j in delay:
            r=events[j]
            ed.append(r)
            assert ix.add(r) is None
            never.add(r)
            w,ids,s=whole(ed,base=before,prior=frontier)
            scanned+=s
            assert ix.forward==never.forward==w
            assert len(ix.records)<=2
        frontier=ids
        assert not ix.records and not ix.wait and not ix.missing
        assert ix.closed({"A":i+1,"B":2*(i+1)},("A","B"))
        if i%50==0:
            ix.add(events[0]);assert not ix.records
        assert ix.component("Base")==("I",)
    assert ix.edge_edits==4*n and ix.publications==3*n
    assert ix.parent_checks==4*n-2
    assert ix.handover_checks<=ix.parent_checks
    assert ix.peak<=3 # one immediately enabled event may enter before drain
    assert never.publications==ix.publications
    assert len(never.records)==3*n
    return scanned

def main():
    for n in (1,10,512):
        for order in permutations(range(3)):measure(n,order)
    # Over-budget gaps do not silently confer eligibility. Two accepted
    # blocked receipts can be retained without dropping their prerequisites.
    lost=Index(retire=True,budget=2)
    all_=list(periods(4))
    for g in (0,1):
        assert lost.add(all_[g][2]) is None
    assert lost.add(all_[2][2])=="needs retransmission"
    assert len(lost.records)==2 and not lost.closed({"A":3,"B":6},("A","B"))
    for g in range(3):
        for x in all_[g]:
            assert lost.add(x) is None
    assert lost.closed({"A":3,"B":6},("A","B")) and not lost.records
    print("Six delivery orders through 512 qualified cycles: exact same received-prefix relation; constant pending history under the stated window.")
    print("Overflow refuses an unqualified advance; retransmission can resume. Source and archive storage are separate costs.")
if __name__=="__main__":main()
