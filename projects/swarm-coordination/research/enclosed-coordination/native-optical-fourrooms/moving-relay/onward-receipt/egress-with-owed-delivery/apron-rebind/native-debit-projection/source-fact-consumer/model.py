"""Finite optical exploration/receipt continuation on source-generated maps."""
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from source_grid import HOME,TARGET,RELAY,observe_at,contact_at,move_at,relay_pose,camera_and_contact,BPERIOD,BHOME,reverse_at
from episode import close,cells,Step,serialized

W=tuple((i,True,l,r,A,B,R) for i in (0,2) for l in (False,True) for r in (False,True)
        for A in (5,6) for B in (3,4,5) for R in (False,True))
MENU=("L","R","F","wait","relay","finish")
START=(3,2,0)
MAP={"L":0,"R":1,"F":2}

@dataclass(frozen=True)
class S:
    w:tuple
    p:tuple=START
    carried:bool=False
    receipt:bool=False
    # finish pays a distinct egress obligation, no credit from radio alone.
    finished:bool=False
    phase:int=0
    stopped:bool=False # only unsafe violation to the proof checker
    must_return:bool=False
    returned:bool=False
    clock:int=0
    hold_receipt:bool=True
    custody:bool=False
    offered:bool=False
    @property
    def work(self):
        # The pinned compiler uses 7 as its accepting port grade. This
        # port proves inspection, safe egress and a completed offer only.
        return 7 if self.finished and self.carried and self.offered else 0

def effective(s):
    return (s.w[0],s.w[1],s.carried and s.w[2])

def view(s):
    cam,_=camera_and_contact(effective(s),*s.p,s.clock,s.w[3])
    return (cam,s.carried,s.receipt,s.finished,s.returned,s.clock)

def update(s,a):
    if s.finished:return ()
    x=s.p;visited=s.carried;done=s.finished
    offered=s.offered or (s.custody and s.clock==(1 if s.w[5] else 0))
    timing=(s.clock,)
    if a in MAP:
        x=move_at(effective(s),*s.p,MAP[a])
        if a=="F" and x==s.p:return ()
        visited=visited or x[:2]==TARGET
    elif a=="wait":pass
    elif a=="relay":
        if not visited or s.receipt or (s.must_return and not s.returned):return ()
        if not s.hold_receipt:timing=(s.clock,(s.clock+1)%BPERIOD)
    elif a=="finish":
        if not (visited and x[:2]==HOME and s.clock==0 and offered):return ()
        done=True
    else:raise ValueError(a)
    nc=(s.clock+1)%BPERIOD if not done else s.clock
    p=relay_pose(s.w[0],s.w[3],s.clock)[:2]
    q=relay_pose(s.w[0],s.w[3],nc)[:2]
    if x[:2]==q or (s.p[:2]==q and x[:2]==p):return ()
    returned=s.returned or (visited and x[:2]==HOME)
    world=(s.w[0],s.w[1],visited and s.w[2])
    out=set()
    for c in timing:
        held=s.custody or (a=="relay" and camera_and_contact(world,*x,c,s.w[3])[1])
        ack=s.receipt or (held and s.w[4]==5 and reverse_at(world,*x,c,s.w[3]))
        out.add(S(s.w,x,visited,ack,done,s.phase+1,False,s.must_return,returned,nc,s.hold_receipt,held,offered))
    return tuple(out)

def norm(c):
    return frozenset(S(s.w,s.p,s.carried,s.receipt,s.finished,0,False,s.must_return,s.returned,s.clock,s.hold_receipt,s.custody,s.offered) for s in c)

@lru_cache(None)
def successors(B,a):
    buckets={}
    for s in B:
        out=update(s,a)
        if not out:return ()
        for x in out:buckets.setdefault(view(x),set()).add(x)
    return tuple(norm(b) for b in buckets.values())

class Adapter:
    CUT=100
    def view(self,s,grade):return view(s)
    def transitions(self,s,a,grade):return update(s,a)
    def menu(self,cut):return MENU

def root(worlds=W,must_return=False,hold_receipt=True):
    return frozenset(S(w,must_return=must_return,hold_receipt=hold_receipt) for w in {w[:5]+(w[6],) for w in worlds})

def fixedpoint(initial):
    # Standalone exact direct earliest positive reachability over common
    # observation cells. Do not collapse receipts to robot pose.
    frontier=deque(initial); seen=set(initial); adj={}
    while frontier:
        b=frontier.popleft()
        a=tuple((x,s) for x in MENU if (s:=successors(b,x)))
        adj[b]=a
        for _,bs in a:
            for z in bs:
                if z not in seen:
                    seen.add(z);frontier.append(z)
    value={b:0 for b in seen if all(s.finished for s in b)}
    choose={}
    while True:
        before=len(value); insert={}
        for b in seen-value.keys():
            candidates=[(1+max(value[z] for z in bs),a) for a,bs in adj[b]
                        if all(z in value for z in bs)]
            if candidates:insert[b]=min(candidates)
        for b,(d,a) in insert.items():value[b]=d;choose[b]=a
        if len(value)==before:return value,choose,adj

def model(initial):
    # Proof-side finite-horizon recursion with Bellman branches, independently
    # directed by live local future cones (never subject to known chosen truth).
    @lru_cache(None)
    def solve(B,T):
        if all(s.finished for s in B):return "done"
        if T<=0:return None
        for a in MENU:
            bs=successors(B,a)
            if bs and all(solve(b,T-1) is not None for b in bs):return a
        return None
    return solve

def make(worlds=W,must_return=False,hold_receipt=True):
    k=Adapter()
    # The first actually observed post-fault view at a fixed reached pose
    # partitions the scope without supplying which world realized.
    groups={}
    for z in root(worlds,must_return,hold_receipt):groups.setdefault(view(z),set()).add(z)
    cells0=tuple(map(frozenset,groups.values()))
    value,choose,_=fixedpoint(cells0)
    solver=model(cells0)
    for B in cells0:
        h=value[B]
        assert solver(B,h) and not solver(B,h-1)
    def mint(B):
        out={}
        def visit(b):
            if b in out:return
            h=value[norm(b)]
            action=solver(norm(b),h)
            out[b]=Step(next(iter(b)).phase,action,())
            if action!="done":
                for z in cells(k,b,action).values():visit(z)
        visit(B)
        def validate(k,b,s):assert s==out and b==B
        # Cut 0: the compiler starts from the first observed native cell.
        img=close(k,B,{},0,{B:out},validate,"minigrid-native-fourrooms/qualified-rebound-apron/"+("held" if hold_receipt else "adjacent-order")+"/v1")
        return serialized(img.scope,img.nodes).decode(),img.digest,value[norm(B)]
    return ({view(next(iter(B))):mint(B) for B in cells0},
            tuple(sorted((tuple(sorted(x.w for x in B)),value[B]) for B in cells0)))

if __name__=="__main__":
    imgs,stats=make()
    print(stats)
    for w in W:
        v,_,_=fixedpoint((norm({S(w)}),))
        print(w,v[norm({S(w)})])
