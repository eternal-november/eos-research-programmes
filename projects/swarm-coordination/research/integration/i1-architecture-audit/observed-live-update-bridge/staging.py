"""Finite bridge adapter for actual RWARE #987 native replay leaves."""
from itertools import product
from pathlib import Path
import sys
from bridge import Atom,Bridge,Edge,Move
from monitor import Duties
sys.path.insert(0,str(Path(sys.argv[3]).resolve()))
import fixed as f

# Concrete atoms retain hypothetical future support. The controller never
# receives the index except at the declared information cut.
# (first blockage, attempted masks, future blockage, paid-state marker).
class Staging:
    def __init__(self, budget, reveal, leaf, forced=()):
        self.b=budget
        self.q=reveal
        self.leaf=leaf
        self.forced=tuple(forced)
    def inputs(self,p):
        _,m,h,_=p
        return ((h if len(m)>=self.q else None,p),)
    def condition(self,p):return len(p[1])==5 # effect cut; evidence only through input label
    def end(self,p):return bool(p[3] and p[3].done)
    def moves(self,p):
        if len(p[1])<len(self.forced):
            return (Move(self.forced[len(p[1])]),)
        if len(p[1])<5:
            return tuple(Move(m) for m in range(4))
        return (Move("hold"),Move(0,True),Move(1,True))
    def edge(self,p,m):
        initial,acts,future,status=p
        if status is not None:return ()
        if len(acts)<5:
            assert isinstance(m.effect,int)
            v=(*acts,m.effect)
            if (v[0]>>initial&1) or sum(x.bit_count() for x in v)>self.b:
                return ()
            return (Edge((initial,v,future,None),True,False),)
        if m.effect=="hold":
            assert self.leaf[initial,acts,future,"hold"] is None
            return (Edge((initial,acts,future,Duties().at_cut(0,1,6,6)),True,True),)
        observed=self.leaf[initial,acts,future,m.effect]
        if observed!=m.effect:
            return () # denied by the authored effect permission; no claim of collision
        return (Edge((initial,acts,future,Duties().at_cut(1,1,6,6)),False,True),)

def replay(initial,acts,future,attempt,native_reveal=False):
    q=f.prepare()
    paid=f.stage(q,f.TOP,initial,f.LEFT,0)
    f.rearm(q,f.TOP,initial,acts)
    return f.stage(q,f.TOP-2,future,paid,1,
                   force=None if attempt=="hold" else attempt,oracle=not native_reveal)

def native_tables():
    leaf={}
    for initial in (0,1):
        for acts in product(range(4),repeat=5):
            if acts[0]>>initial&1 or sum(a.bit_count() for a in acts)>3: continue
            for future in (0,1):
                for cmd in ("hold",0,1):
                    leaf[initial,acts,future,cmd]=replay(initial,acts,future,cmd)
    assert len(leaf)==1560
    return leaf

def direct(table,i,b,q,forced=()):
    # No switch bits or sets-of-states recursion. Group successful whole
    # suffixes by the exact common issued prefix available at disclosure.
    saw={}
    for (initial,m,h,action),result in table.items():
        if initial!=i or result is None or action!=result or sum(a.bit_count() for a in m)>b: continue
        if m[:len(forced)]!=tuple(forced): continue
        key=m[:q] if q<=5 else (m,action)
        saw.setdefault(key,set()).add(h)
    return any(x=={0,1} for x in saw.values())

def test():
    leaf=native_tables()
    both=0
    for i in (0,1):
        support0=frozenset(Atom((i,(),h,None)) for h in (0,1))
        for b in range(4):
            for q in range(7):
                rules=Staging(b,q,leaf)
                game=Bridge(rules)
                rank=game.rank(support0,6)
                expected=direct(leaf,i,b,q)
                assert (rank is not None)==expected
                assert expected==((b>=3 and q<=5) or (b==2 and q<=4))
                if not expected:
                    continue
                assert rank==6 and game.rank(support0,5) is None
                both+=1
                # Re-execute the synthesized policy on each physical branch.
                # The branch variable supplies the test oracle, not choose().
                for h in (0,1):
                    cell=support0
                    commands=[]
                    for t in range(6):
                        obs=h if t>=q else None
                        m,cell=game.choose(cell,6-t,obs)
                        if t<5:
                            assert not m.switch
                            commands.append(m.effect)
                        else:
                            assert m.switch and replay(i,tuple(commands),h,m.effect)==m.effect
                            if q==5:
                                # In positive late cells both carriers are
                                # restaged; the pinned native final read drives
                                # the same action at its legitimate source.
                                assert replay(i,tuple(commands),h,m.effect,True)==m.effect
    assert both==22
    # The independent side transition is not blocked by solver delay.
    # Delay is assigned in model slots, not inferred from compute time.
    for i in (0,1):
        support0=frozenset(Atom((i,(),h,None)) for h in (0,1))
        for learned_within in range(6):
            passive=(0,)*learned_within
            fallback=tuple((1<<i) if n==3 else 0 for n in range(learned_within))
            for template,last in ((passive,3),(fallback,4)):
                rules=Staging(2,4,leaf,template)
                game=Bridge(rules)
                result=game.rank(support0,6)
                assert (result is not None)==direct(leaf,i,2,4,template)==(learned_within<=last)
                for h in (0,1):
                    if result is None:
                        assert replay(i,template+(0,)*(5-len(template)),h,"hold") is None
                    else:
                        cell=support0
                        issued=()
                        for t in range(6):
                            action,cell=game.choose(cell,6-t,h if t>=4 else None)
                            if t<5:issued=(*issued,action.effect)
                            else:assert replay(i,issued,h,action.effect)==action.effect
    print("Solver-readiness experiment: wait-only holds until cut 3; preinstalled safe partial staging raises it to cut 4.")
    # Safe fallback does not falsely report a paid gate, but all four
    # native replays still advance the independent side by the same cut.
    for i,h in product((0,1),repeat=2):
        assert replay(i,f.full_rearm(i),h,"hold") is None
    print("RWARE: 1,560 native leaves; exact direct and bridge agree on 56 budget/timing cells.")
    print("22 winning cells replayed: 44 native paid-duty and side-duty runs.")
    print("Two commands work iff reveal leaves at least one staging step; three work even with final-only reveal, but not with total loss.")
if __name__=="__main__":test()
