"""Screen receiver-local qualified offer in a fixed tail, before native transfer."""
from itertools import product

def run(old,scope,shared,lost,cap,due,current):
    paid=old!="pending-loss"
    hold=scope if paid and current else 0
    delivered=not lost and hold>0
    live=int(old=="pending-ok")+int(shared and delivered)
    # With one possible precommit loss, cut 2 is the last admissible
    # send. The reservation/route proof must cover the final commit,
    # not merely transport. Failed physical-native admission costs
    # nothing under this *proposed* source-local pre-send guard.
    local=hold>=3 and due>=3 and live+4<=cap
    distant=delivered and local
    return distant, local

def main():
    all_rows=list(product(("history","pending-ok","pending-loss"),(2,3),(0,1),(0,1),(4,5),(2,3)))
    assert len(all_rows)==96
    remote,local=map(sum,zip(*(run(*w,True) for w in all_rows)))
    assert (remote,local)==(4,10)
    gain=[w for w in all_rows if run(*w,True)==(False,True)]
    assert len(gain)==6 and all(w[3]==1 for w in gain)
    assert all(run(*w,False)==(False,False) for w in all_rows)
    print("Candidate one-cut reservations: 4 remote-cue positive profiles, 10 if the dispatch owner can qualify current scope locally.")
    print("Six newly eligible modeled profiles; all lose the hold cue. Native source qualification and ordinary local-guard comparison not yet run.")
if __name__=="__main__":main()
