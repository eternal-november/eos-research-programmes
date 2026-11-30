"""One checked image for two effect ports; only arrived information can select an arm."""
from dataclasses import dataclass,replace
from itertools import product
from episode import close,split,cells,Step,Cursor,serialized

@dataclass(frozen=True)
class S:
    arm:int|None
    allowed:bool
    visible:bool
    stable:bool
    phase:int=0
    result:int|None=None
    work:int=0
    stopped:bool=False

class K:
    CUT=3
    def menu(self,p):
        return (("prepare",),("observe",),("decline","take0","take1","delegate"),("diagnostic",))[p]
    def view(self,s,_):
        if s.phase==1:return ('allow',s.allowed)
        if s.phase==2:return ('notice',s.arm if s.visible else None)
        if s.phase==3:return ('actually-finished',s.result)
        if s.phase==4:return ('G',True)
        return None
    def transitions(self,s,a,_):
        p=s.phase
        if a not in self.menu(p):return ()
        new=replace(s,phase=p+1)
        if p==2:
            if a=='delegate' and not s.allowed:return ()
            if a in ('take0','take1') and (not s.visible or a!='take'+str(s.arm)):return ()
            done=s.arm if s.stable and a!='decline' else None
            new=replace(new,result=done)
        if p==3:new=replace(new,work=7)
        return (new,)
    def choose(self,B):
        s=next(iter(B))
        if s.phase==0:return 'prepare'
        if s.phase==1:return 'observe'
        if s.phase==3:return 'diagnostic'
        if s.phase==4:
            assert all(x.work==7 for x in B)
            return 'done'
        known={self.view(x,'local')[1] for x in B}
        assert len(known)==1
        v=next(iter(known))
        if v is not None:return 'take'+str(v)
        return 'delegate' if all(x.allowed for x in B) else 'decline'
    def make(self,*_):return lambda B:(self.choose(B),)

def mint(k,B):
    m={}
    def visit(q):
        if q in m:return
        s=next(iter(q));a=k.choose(q)
        m[q]=Step(s.phase,a,())
        if a!='done':
            for v in cells(k,q,a).values():visit(v)
    visit(B)
    return m

def verify(k,B,suffix):
    assert suffix==mint(k,B)

R=frozenset(S(*j) for j in product((0,1,None),(False,True),(False,True),(False,True)))

def image():
    k=K();pref,tail=split(k,R,2,mint)
    out=close(k,R,pref,2,tail,verify,'typed-contingent-local-effect-v1')
    for s in R:
        rt=Cursor.load(serialized(out.scope,out.nodes),out.digest)
        for _ in range(4):
            a=rt.action(s.phase)
            s,=k.transitions(s,a,'qualified')
            rt.cross(s.phase,k.view(s,'local'))
        assert rt.action(4)=='done'
        assert s.result==expect(s.arm,s.allowed,s.visible,s.stable) and s.work==7
    return out

def expect(arm,allowed,visible,stable):
    return arm if stable and (allowed or visible) else None

class Direct:
    """Same-information ordinary staged decision rule; no kernel reuse."""
    def __init__(self):self.a=False;self.known=None
    def action(self,p):
        if p==2:
            if self.known is not None:return 'take'+str(self.known)
            return 'delegate' if self.a else 'decline'
        return ('prepare','observe','?', 'diagnostic','done')[p]
    def cross(self,p,x):
        if p==1:self.a=x[1]
        if p==2:self.known=x[1]

def choose(rt,grant,noticed):
    assert rt.action(0)=='prepare'
    rt.cross(1,('allow',grant));assert rt.action(1)=='observe'
    rt.cross(2,('notice',noticed))
    return rt.action(2)

def finish(rt,real):
    rt.cross(3,('actually-finished',real));assert rt.action(3)=='diagnostic'
    rt.cross(4,('G',True));assert rt.action(4)=='done'

if __name__=='__main__':
    o=image();print(o.digest, len(o.nodes))
    print(len(R),'exact source-envelope worlds checked; protected work and optional result distinct')
