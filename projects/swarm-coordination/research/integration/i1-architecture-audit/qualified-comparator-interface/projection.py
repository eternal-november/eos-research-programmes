"""Ablate interpretation, not execution. Same frozen strategic search on both missions."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from itertools import product
import sys

def same_actions(k,b):
    win=k.make("local","qualified")
    seen=set()
    def visit(z):
        a=win(z)
        if z not in seen:
            seen.add(z)
            assert a==k.direct(z,"qualified","local"),"different feasible trees under same information"
            if a!=("done",):
                for choice in k.menu(next(iter(z)).phase):
                    if next(iter(z)).phase > k.CUT or any(s.stopped for s in z):
                        break
                    for child in k.advance(z,choice,"qualified","local"):
                        visit(child)
        return a
    return visit(b)

def warehouse():
    import reuse_old_byte as x
    import route
    f=x.support(("pending","settled"))
    def read(q,mode,cap,projection):
        _,row,_=q[0]
        east=any(a[:2]==(3,row) for a in q[1:])
        p,j=row==1 and not east,row==1 and east
        turn=str(int(not east))
        who,data,cue=x.wire(cap,p,j,mode,turn if projection=="extra" and mode=="pending" else None)
        if mode=="settled":
            # The authored c-byte's physical sender also identifies the
            # current turn; this ablation only hides old-payload provenance.
            return {"P":"1","J":"0","-":"-"}[who],True
        qualified={"P":"1","J":"0","-":"-"}[who]
        return (qualified if projection=="full" else cue if projection=="extra" else data),data=="0"
    def project(cap,case,side):
        with patch.object(route,"readout",lambda c,q,m:read(q,m,c,case)):
            k,n=route.bind(cap,side)
            b=frozenset(route.State(1,w) for w in f)
            a=same_actions(k,b)
            b0,=k.advance(b,"LEFT","qualified","local")
            b1=k.advance(b0,"FORWARD","qualified","local")
            branches=[]
            for q in b1:
                v=k.view(next(iter(q)),"local")
                if len(q)>1 and {s.world.fault for s in q}=={"left","right"}:
                    actions=[same_actions(k,frozenset([s])) for s in q]
                    if not side:
                        assert set(actions)=={("LEFT",),("RIGHT",)},actions
                    pending={s.world.fault for s in q if s.world.link=="pending"}
                    branches.append((v, pending))
            return a,branches
    assert project(5,"full",False)[0]==("LEFT",)
    bad,witness=project(5,"payload",False)
    assert not bad and any(v[1]=="0" and p=={"left","right"} for v,p in witness)
    assert not project(5,"extra",False)[0]
    assert project(6,"extra",False)[0]==("LEFT",)
    assert project(5,"payload",True)[0]==("LEFT",)
    # Real native qualified control, including both restart boundaries:
    x.main()
    print("Warehouse strategy: full 5B/4 cuts; no old provenance loses guarantee;"
          " explicit cue at 6B or local observation at 5 cuts restores modeled coverage.")

def brake():
    import shape_bind as s
    def project(scope,can_reserve,hide):
        k=s.bind(can_reserve)
        old=k.view
        def view(n,m):
            v=old(n,m)
            # Do not delete the grant, gap or audit request. Hide only the
            # name-qualified early archive observation from the consumer.
            return (*v[:3],None) if n.phase==6 and hide else v
        with patch.object(k,"view",view):
            b=frozenset(s.Node(w) for w in scope)
            return same_actions(k,b)
    f=s.family()+s.family(force=True)+s.family(capture=False)
    assert project(f,True,False)==(1,)
    assert not project(f,True,True)
    assert project(s.family(),False,True)==(1,)
    assert project(s.family(force=True,uses=(False,)),False,True)==(1,)
    assert not project(f+s.family(force=True,capture=False),True,False)
    # Earn the ambiguous view in two real executions, not from matching
    # marginal domains. Select the existing forced-order native paths that
    # produce the two different exact old results behind one final state.
    forced=s.policy(s.family(force=True),True)
    pair=None
    for a,b in product(forced,repeat=2):
        if a[0].audit and b[0].audit and a[2].x==b[2].x and a[2].first!=b[2].first:
            assert a[2].acted==b[2].acted
            pair=a,b
            break
    assert pair is not None
    for row in pair:
        with TemporaryDirectory() as d:s.native_replay(Path(d),row)
    print("Brake strategy: qualified archive or shapeable final gap; erase only the archive"
          " and forced exact-audit coverage fails although stop-only still works.")
    print("Both finite strategy searches agree per cut/projection. No assertion about a named stack's hidden data.")
if __name__=="__main__":
    {"warehouse":warehouse,"brake":brake}[sys.argv[1]]()
