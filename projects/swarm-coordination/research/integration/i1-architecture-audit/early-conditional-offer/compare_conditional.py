"""Matched physical placement of authority bytes, with actual timed transactions."""
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from itertools import product
import json,sys
from check_tail import effect
from full_floor import Config,act,old_transition,R
from check_owners import exact,wire,expiry
import restart as old

def run(root,w,early,crash):
    path,_=old.old_work(root,"after" if w.old=="history" else "before")
    pending,_=old.read_phase(path)
    a=root/"owner"
    assert act(a,path,"start",0)==["Far",1,0]
    if early:assert act(a,path,"reserve",1,w.expiry)==["Far",1,w.expiry]
    with Popen([str(R/"radio/conditional"),str(w.cap),"0",str(w.shared),str(w.lost),
                "0",str(int(bool(pending))),str(int(w.old=="pending-loss")),str(int(early))],
               stdin=PIPE,stdout=PIPE,text=True) as p:
        A,B,C=(p.stdout.readline().split() for _ in range(3))
        assert A==["O=P","S=Far","I=Base"] and B==["O=J","S=","I=Base"] and C==["O=J","S=Far","I=Base"]
        p.stdin.write((wire[w.expiry] if early else "n")+"\n");p.stdin.flush()
        arrived,total,sent=map(int,p.stdout.readline().split())
        byte=int(w.old=="pending-ok")
        assert arrived==byte and total==byte+int(early and w.shared and not w.lost) and sent==bool(pending)+int(early)
        pay=old_transition(path,arrived)
        offer=act(a,path,"activate" if early else "offer",1,0 if early else w.expiry)
        authorized=pay!="owed"
        assert offer==["Far",1,w.expiry if authorized else 0]
        p.stdin.write(f"{'n' if early else wire[offer[2]]} {int(authorized)}\n");p.stdin.flush()
        sign,debit,attempted=p.stdout.readline().split()
        assert sign==(wire[w.expiry] if authorized and not w.lost else "n")
        assert int(debit)==byte+int(not early and w.shared and sign!="n")
        assert int(attempted)==bool(pending)+(1 if early else bool(offer[2]))
        end=min(w.due,expiry[sign])-1
        plan=exact(sign,int(debit),w.cap,end)
        possible=bool(authorized and not w.lost and w.due==3 and w.expiry==3 and
                      4+byte+(0 if early else w.shared)<=w.cap)
        assert bool(plan)==possible
        a2=act(a,path,"rebind",2);a3=act(a,path,"state",3)
        assert a2[0]==a3[0]==("Far" if early or authorized else "J")
        assert act(a,path,"state",4)[:2]==["J",2]
        p.stdin.write(f"{plan} {w.due} {a2[0]} {a3[0]}\n");p.stdin.flush()
        o,s,i,ref,count,extra=map(int,p.stdout.readline().split())
        assert (o,s,i,ref,count,extra)==(1,plan,1,0,4*bool(plan),0)
        assert p.wait(timeout=4)==0
    applied=effect(root/"application",s,expiry[sign],w.due,crash) if s else 0
    assert bool(applied)==possible
    return possible,int(attempted),authorized

def main():
    n={False:0,True:0};gain=0;extra=0
    # Focus on the declared old role split and on the actual useful
    # long-hold/late-deadline cell while retaining both receipt failures
    # and the two app crash points. Proof placement never selected by outcome.
    with TemporaryDirectory() as t:
        root=Path(t)
        for j,(a,shared,lost,cap,crash) in enumerate(product(
                   ("history","pending-ok","pending-loss"),(0,1),(0,1),(4,5),("after","before"))):
            state=Config(a,3,shared,lost,cap,3)
            matched=[]
            for early in (False,True):
                tag=root/f"{j}-{int(early)}";tag.mkdir()
                q=run(tag,state,early,crash);n[early]+=int(q[0]);matched.append(q)
            current,held=matched
            assert current[2]==held[2] and current[0]<=held[0]
            gain+=held[0]>current[0]
            extra+=held[1]-current[1]
    assert n=={False:8,True:12} and gain==4 and extra==16,(n,gain,extra)
    print("One fixed four-duty contract: early conditional reservation serves 12 rather than eight of 48 matched traces.")
    print("Four added traces preserve qualified application across both real exit points; no prior receipt or diagnostic is traded away.")
    print("The advance is not free: 16 speculative proof bytes were attempted for old-return failures.")
    print("The effect is still guarded by the immutable paid result. No new authority is activated for a missed old return.")
if __name__=="__main__":main()
