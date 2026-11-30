"""Execute the shared old and later clauses; compare only the coupled middle."""
from itertools import product
from joint import *
from replay import Pipe
from planning import bfs
import subprocess

ROOT=Path(__file__).resolve().parents[1]/"maze"
RELAYS=((3,6),(0,7))
DIAG=b"G"

def link(x,y,scene,r2):
    return (sum((a-b)**2 for a,b in zip(xy(x),xy(y)))<=r2
            and not block(x,y,walls+tuple(panel(e) for e in sorted(scene)),Q(0)))

def independent(i,h):
    # All shortest-through-own-target path choices with optional waiting,
    # not one arbitrarily chosen shortest route pair.
    G,L,_=graph(i,h);da=distances(A_HOME,{PANELS[i]});db=distances(CUT2,{PANELS[i]})
    S={(A,B)}
    for t in range(1,h+1):
        S={(x,y) for a,b in S for x,y in product(G[a],G[b])
           if (x==a or da[x]==da[a]-1) and (y==b or db[y]==db[b]-1)
           and not conflict(a,x,b,y) and (t!=CUT or (x,y) in L)}
    return (A_HOME,CUT2) in S

def run(i,change,delivered,planner):
    p=Plant(i,change)
    p.move(A,B)
    assert p.inspection
    receipts=[]
    with Pipe([str(ROOT/"native"),"6"]) as radio:
        def send(t,u,v,b,off=False):
            a,bx,c,d,e=radio.ask(f"{t} {u} {v} {b.hex()} {int(off)}").split()
            r=int(a),int(bx),None if c=="-" else bytes.fromhex(c),int(d),int(e)
            receipts.append((t,u,v,r));return r
        av,bv=p.first_views()
        assert av==(None,None) and sorted(bv)==[False,True]
        v=bv.index(True); relay=RELAYS[v];wire=bytes((0x30+v,))
        assert not link(p.b,p.a,p.installed,Q(225,4))
        assert link(p.b,relay,p.installed,Q(225,4)) and link(relay,p.a,p.installed,Q(225,4))
        assert send("1.0625","B","A",wire,True)[:3]==(1,0,None)
        received=send("1.125","B","J",wire,not delivered)[2]
        cue=send("1.1875","J","A",received)[2] if received is not None else None
        assert send("1.25","Side","Far",DIAG)[2]==DIAG
        if cue is None:
            assert not delivered
            # No cue means no coordinated rendezvous proof. A can reach
            # its original safe hold without requiring the hidden panel.
            p.move(START_A,B);p.move(A_HOME,B)
            assert p.a==A_HOME and not p.marked_custody
            return None
        kind=cue[0]-0x30
        assert delivered and kind==i  # evaluator only
        horizon=(4,8)[kind]
        w=planner(kind,horizon)
        assert w
        consistency(kind,w)
        held=None
        for t,(a,b) in enumerate(w,1):
            p.move(a,b)
            if t==CUT:
                assert link(p.a,p.b,p.installed,R2)
                assert p.t==3
                held=send("3.125","A","B",p.inspection)[2]
                assert held==p.inspection
                assert send("3.25","B","A",b"K")[2]==b"K"
                p.marked_custody=True
        assert (p.a,p.b)==(A_HOME,CUT2) and held==p.inspection
        assert p.checked_cut
        view=p.second_view();assert view==change
        # Common later local policy only consumes the qualified second read.
        allowed=set((PANELS[kind],))|({SECOND} if view else set())
        tail=bfs(CUT2,lambda b:b==SURFACE,
            lambda b:[v for v in base[b] if edge(b,v) not in allowed])
        assert len(tail)==(3 if view else 1)
        for b in tail:p.move(A_HOME,b)
        assert send(f"{p.t}.125","B","Surface2",held)[2]==p.inspection
        return p.t,tuple(receipts)

def blind_boundary():
    # Give B its whole panel state and even drop the collision condition,
    # increasing possibilities: there is still no common admissible A end.
    choices=[]
    for i in (0,1):
        G,L,_=graph(i,12)
        def reach(x):return {b for a in G[x] for b in G[a]}
        choices.append({a for a in reach(A) for b in reach(B) if (a,b) in L})
    assert choices==[{(1,6),(2,6)},{(0,7),(1,7)}]
    assert not choices[0]&choices[1]
    assert all(tuple(panel_hit(p,e,{PANELS[i]}) for e in PANELS)==(None,None)
               for p in near(A) for i in (0,1))
    print("no common early rendezvous without the cue:",*(sorted(x) for x in choices))

def main():
    blind_boundary()
    for i in (0,1):
        assert not independent(i,(4,8)[i])
    for i,change,deliver in product((0,1),(False,True),(False,True)):
        a,b=(run(i,change,deliver,pl) for pl in (published,direct))
        assert a==b # exact transmission tape and completion, not identical routes
        assert (a is not None)==deliver
        print(i,int(change),int(deliver),"complete at" if deliver else "no custody",a[0] if a else "-")
    print("16 matched native contact, custody, and egress runs; all separate diagnostics delivered")
if __name__=="__main__":main()
