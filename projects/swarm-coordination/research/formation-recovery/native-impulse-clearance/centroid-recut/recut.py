"""Use the existing episode compiler on physical, one-cut source claims."""
from dataclasses import dataclass
from itertools import product
from episode import Step,close,Cursor,serialized,Reject

@dataclass(frozen=True)
class State:
    xyz:tuple
    labels:str=""
    phase:int=0
    work:int=0
    stopped:bool=False

class Port:
    CUT=0
    def __init__(self,a,k,budget,T,h,grade):
        self.a,self.k,self.budget,self.T,self.h,self.grade=a,k,budget,T,h,grade
    def menu(self,cut):return ("apply",)
    def view(self,s,plane):
        return ("qualified",s.labels)
    def transitions(self,s,action,plane):
        assert action=="apply"
        r,v,c,w=s.xyz
        ok=True
        for j in range(65):
            dt=j*self.h; impulse=self.a*self.h*self.h*j*(j+1)/2
            R=r+v*dt+impulse; C=c+w*dt+self.k*impulse
            ok=ok and 1<=R<=1.5 and abs(C)<=self.budget
        V=v+self.a*self.T
        label="full" if abs(V)<1e-5 and abs(R-1.25)<1e-5 else "rest" if abs(V)<1e-5 else "bounded"
        if not ok or label!=self.grade:return ()
        return (State((R,V,C,w+self.k*self.a*self.T),label,1,7),)

def select(source,actuator,E,bounds,force_couple,T,h,stamp):
    l,u=bounds;r,v,c,w=source[:4];d=T*(T+h)/2
    if l>u:return None
    nearest=max(l,min(u,(1.25-r-v*T)/d))
    # Candidate generation uses the affine endpoint extremum and the
    # separate stop equation, never an already-completed recovery grade.
    menu=tuple(dict.fromkeys(x for x in (-v/T,nearest,l,u,0) if l<=x<=u))
    # A source contract for the eight-digit report and numerical guard.
    # Coarse corners are deliberately checked with room in the path band.
    fog=2e-7
    states=frozenset(State(tuple(x+e for x,e in zip(source[:4], offsets)))
                     for offsets in product((-fog,fog),repeat=4))
    for grade in ("full","rest","bounded"):
        for a in menu:
            if grade=="bounded":
                V=v+a*T
                if not abs(V)>1e-5+fog:continue
            if grade=="rest":
                R=r+v*T+a*d
                if not abs(R-1.25)>1e-5+fog*(1+T):continue
            p=Port(a,force_couple,E,T,h,grade)
            out=frozenset(t for s in states for t in p.transitions(s,"apply",None))
            if not out:continue
            tail={states:Step(0,"apply",()),out:Step(1,"done",())}
            try:image=close(p,states,{},0,{states:tail},lambda _,b,t:None,
                          f"centroid-cut/{actuator}/{stamp}/{E}/{grade}")
            except Reject:continue
            cur=Cursor.load(serialized(image.scope,image.nodes),image.digest)
            assert cur.action(0)=="apply"
            try:cur.cross(1,("qualified","invented completion"))
            except Reject:pass
            else:raise AssertionError("an unqualified receipt advanced the cursor")
            return a,grade,cur
    return None
