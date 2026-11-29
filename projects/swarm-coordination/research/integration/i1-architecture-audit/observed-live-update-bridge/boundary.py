from bridge import Atom,Bridge,Edge,Move
from monitor import Duties

class OneSlot:
    def __init__(self,halt=False):self.halt=halt
    def moves(self,_):return [Move("L",True),Move("R",True)]
    def condition(self,_):return True
    def end(self,p):return p[1].done
    def inputs(self,p):
        # One true underlying early stop cannot be dropped from a union.
        return [] if self.halt and p[0]=="R" else [("same",p)]
    def edge(self,p,m):
        target,due=p
        # Already paid: authorized exact-once retry is a non-paying no-op.
        effect=int(due.old=="owed" and target==m.effect)
        out=due.at_cut(effect,0,1,1)
        return [Edge((target,out),True,True)]

def cell(*rows):
    return frozenset(Atom((side,Duties(credit,"paid"))) for side,credit in rows)

A=cell(("L","owed"),("R","paid"))
B=cell(("L","paid"),("R","owed"))
X=A|B
g=Bridge(OneSlot())
assert g.rank(A,1)==g.rank(B,1)==1 and g.rank(X,1) is None
assert g.choose(A,1,"same")[0]==Move("L",True)
assert g.choose(B,1,"same")[0]==Move("R",True)
for i in (0,1):assert {a.plant[i] for a in A}=={b.plant[i] for b in B}
assert Bridge(OneSlot(halt=True)).rank(A,1) is None
assert Bridge(OneSlot(halt=True)).rank(B,1) is None
assert Duties().at_cut(0,1,1,1).at_cut(1,0,2,1).old=="failed"
assert Duties("paid","paid").at_cut(1,0,1,1).old=="failed"
confirmed=Duties().at_cut(1,1,1,1)
assert confirmed.done
assert Bridge(OneSlot()).rank(frozenset({Atom(("L",Duties("owed","paid")),True,True)}),0) is None
# Bookkeeping finiteness: moving to a terminal state while keeping debt,
# even if the switch was raised, never satisfies the objective.
print("Monitor boundary: same plant/debt marginals require opposite moves; their product and an admitted stop lose.")
