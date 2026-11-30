"""Proof-side finite source envelopes for the unchanged episode compiler."""
from dataclasses import dataclass,replace
from itertools import product
from episode import close,split,cells,Step,Cursor,serialized

@dataclass(frozen=True)
class S:
    route:str
    expiry:int
    offered:bool
    grant:bool
    late:bool
    phase:int=0
    prep:bool=False
    first:bool=False
    raw:bool=False
    waited:bool=False
    second:bool=False
    swapped:bool=False
    work:int=0
    stopped:bool=False

ROOT=frozenset(S(*w) for w in product(("direct","relay","blocked"),(9,10,11,12),
                                  (False,True),(False,True),(False,True)))

class Kernel:
    CUT=4
    def menu(self,p):
        return (("offer",),("stay","stage"),("stay","exchange-now","await","retreat"),
                ("continue","exchange-late","retreat-late"),("diagnostic",))[p]
    def transitions(self,s,a,_):
        p=s.phase;d={"phase":p+1}
        if a not in self.menu(p):return ()
        if p==1:
            d["prep"]=a=="stage"
            if a=="stage":
                if not s.offered or s.expiry<10:return ()
                d["first"]=s.route=="direct" and s.grant
                d["raw"]=s.route=="direct"
        if p==2:
            if not s.prep and a!="stay":return ()
            if s.prep and a not in ("exchange-now","await","retreat"):return ()
            if a=="exchange-now":
                if not (s.first and s.expiry>=11):return ()
                d["swapped"]=True
            if a=="await":
                if s.expiry<12:return ()
                d["waited"]=True
                d["second"]=s.grant and (s.route=="relay" or s.late)
                d["raw"]=s.route=="relay" or s.late
        if p==3:
            if s.waited:
                if a not in ("exchange-late","retreat-late"):return ()
                if a=="exchange-late":
                    if not s.second:return ()
                    d["swapped"]=True
            elif a!="continue":return ()
        if p==4:d["work"]=7
        return (replace(s,**d),)
    def view(self,s,_):
        if s.phase==1:return ("offer",s.offered,s.expiry if s.offered else 0)
        if s.phase==2:return ("pad",s.prep,s.first,s.raw)
        if s.phase==3:return ("later",s.waited,s.second,s.raw if s.waited else False)
        if s.phase==4:return ("roles",s.swapped)
        if s.phase==5:return ("G",True)
        return None
    def choose(self,B):
        s=next(iter(B));p=s.phase
        # Non-waivable duties are continuity of both supports, independent
        # report G. Complete the extra exchange when warranted by this view.
        if p==0:return "offer"
        if p==1:return "stage" if all(x.offered and x.expiry>=10 for x in B) else "stay"
        if p==2:
            if not s.prep:return "stay"
            if all(x.first and x.expiry>=11 for x in B):return "exchange-now"
            if all(x.expiry>=12 for x in B) and any(x.grant and (x.route=="relay" or x.late) for x in B):
                return "await"
            return "retreat"
        if p==3:
            if not s.waited:return "continue"
            return "exchange-late" if all(x.second for x in B) else "retreat-late"
        if p==4:return "diagnostic"
        assert p==5 and all(x.work==7 for x in B)
        return "done"
    def make(self,*_):
        return lambda B:(self.choose(B),)

def mint(k,B):
    m={}
    def visit(Q):
        if Q in m:return
        s=next(iter(Q))
        a=k.choose(Q);m[Q]=Step(s.phase,a,())
        if a!="done":
            for qq in cells(k,Q,a).values():visit(qq)
    visit(B);return m

def check(k,B,suffix):
    assert suffix==mint(k,B)

def compile():
    k=Kernel()
    pref,tails=split(k,ROOT,2,mint)
    img=close(k,ROOT,pref,2,tails,check,"opaque-elbow-qualified-cyclic-support-v1")
    # The runtime gets this compiled image, not the graph or a world model.
    Cursor.load(serialized(img.scope,img.nodes),img.digest)
    return img
