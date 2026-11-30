"""Positive live invalidation with a different reservation, not just refusal."""
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from episode import close,cells,Step,serialized
from parent_study import Pipe,qualify,verified,ROOT,CUT,SOURCES,GAPS,d,horizon,gamma,F
GAPS["mid"]=((d,F(5,4)),(F(5,4)+gamma,horizon))

WINDOWS={"flex":("early","mid","tail"),"early-only":("early",),"tail-only":("tail",),"mid-only":("mid",)}

def ordered(profile,before,*,oracle=False):
    return tuple(a for a in WINDOWS[before] if verified(profile,a,oracle=oracle))
def select(allowed,offer):
    return next((q for q in offer if q in WINDOWS[allowed]),"none")

@dataclass(frozen=True)
class World:
    phase:int
    order:int
    profile:str
    before:str
    after:str
    effect:str
    settled:str=""
    work:int=0
    stopped:bool=False

from dataclasses import replace
class Source:
    CUT=2
    def menu(self,k):return ("prior-pulse",) if k==0 else ("early","early+mid+tail","mid+tail")
    def view(self,s,kind):
        return ("pose-class",s.profile,s.before) if s.phase==1 else ("settled",7,s.settled)
    def transitions(self,s,a,kind):
        if s.phase==0 and a=="prior-pulse":return (replace(s,phase=1),)
        if s.phase==1:
            offer=tuple(a.split("+"))
            if offer!=ordered(s.profile,s.before):return ()
            selected=select(s.after,offer)
            if selected=="none" or not verified(s.profile,selected) or s.effect not in ("quiet","small"):return ()
            return (replace(s,phase=2,settled=selected,work=7),)
        return ()

def mint():
    k=Source()
    support={("strong","flex",a) for a in ("flex","tail-only","mid-only")} | {
      ("reduced","flex",a) for a in WINDOWS} | {("reduced","early-only","early-only")}
    root=frozenset(World(0,i,p,a,b,q) for i,q,(p,a,b) in product((0,1),("quiet","small"),support))
    front={}
    for cell in cells(k,root,"prior-pulse").values():
        s=next(iter(cell))
        offer="+".join(ordered(s.profile,s.before))
        front[cell]={cell:Step(1,offer,()),**{u:Step(2,"done",()) for u in cells(k,cell,offer).values()}}
    def audit(k,B,tail):
        a=tuple(tail[B].action.split("+"))
        assert all(a==ordered(s.profile,s.before,oracle=True) and
                   select(s.after,a) in WINDOWS[s.after] for s in B)
    return close(k,root,{root:"prior-pulse"},1,front,audit,"brake-live-reservation-menu")

def check(im,index,profile,before,after,effect,method):
    with TemporaryDirectory() as td:
        ledger=Path(td)/"owner"
        ledger.write_text(f"{before} 0\n")
        r=None
        if method=="image":
            r=Pipe(["python3","-B","serve_image.py"])
            assert r.rpc([serialized(im.scope,im.nodes).decode(),im.digest])==["ready"]
            assert r.rpc(["select",0])==["accepted","prior-pulse"]
        p=Pipe([str(ROOT/"plant"),str(index),profile,str(CUT),str(ledger),
                "direct" if method=="direct" else "ratio",effect])
        try:
            obs=qualify(p.read())
            assert obs==("pose-class",profile,before)
            if r is not None:
                assert r.rpc(["observe",1,obs])==["accepted",None]
                state,offer=r.rpc(["select",1]);assert state=="accepted"
            else:
                a=ordered(obs[1],obs[2],oracle=True)
                assert a
                offer="+".join((a[0],) if method=="single-mid" else (a[-1],) if method=="single-tail" else a)
            if after!=before:
                subprocess.run(["python3","-B","authority.py",str(ledger),after],check=True)
                assert ledger.read_text()==after+" 1\n"
            p.send(offer)
            bound,chosen,actual,at,epoch,box=p.read().split();assert bound=="bound"
            at=int(at)
            assert bool(int(box))==(effect!="large")
            assert int(epoch)==int(after!=before)
            reference=select(after,offer.split("+")) if box=="1" else "none"
            assert chosen==reference
            assert actual==(chosen if chosen!="none" else "early")
            assert at=={"tail":8256,"mid":7680,"early":6144}[actual]
            fx,l,u,steps=p.read().split();assert fx=="side-effect"
            _,_,fault,*states=p.read().split()
            m=tuple(map(float,states))
            stop=max(m[6:8])<3e-5
            clear=int(fault)==-1
            side=abs(m[-1]-1/32)<1e-6 and tuple(map(int,(l,u,steps)))==(at,at+192,192)
            assert side
            if r:
                evidence=("settled",7,actual) if chosen!="none" and stop and clear and side else ("owed",)
                status=r.rpc(["observe",2,evidence])
                if chosen!="none":assert status==["accepted",None] and r.rpc(["select",2])==["accepted","done"]
                else:assert status[0]=="refused"
            return offer,chosen,actual,clear,stop,side
        finally:
            p.close()
            if r:r.close()

def main():
    im=mint()
    print("one image",len(im.nodes),"nodes")
    cases=(
        ("reduced","flex","flex","quiet","early"),
        ("reduced","flex","early-only","quiet","early"),
        ("reduced","flex","tail-only","quiet","tail"),
        ("reduced","flex","tail-only","small","tail"),
        ("strong","flex","tail-only","small","tail"),
        ("strong","flex","mid-only","small","mid"),
        ("strong","flex","early-only","quiet","none"),
        ("reduced","flex","tail-only","large","none"),
        ("reduced","early-only","early-only","small","early"),
    )
    for p,a,b,q,chosen in cases:
        outcomes={check(im,i,p,a,b,q,m) for i,m in product((0,1),("image","direct"))}
        assert len(outcomes)==1
        row=outcomes.pop()
        assert row[1]==chosen
        if chosen!="none":assert all(row[3:])
        if p=="strong" and b=="early-only":assert row[3:]==(False,True,True)
        print(p,a,b,q,*row)
    # The stronger alternative tail remains qualified before and after the
    # extra nudge. The oldest incumbent booking still executes in the old
    # window if no new valid reservation is possible, but then violates
    # combined clearance. This is a dependency ablation, not the baseline.
    for i in (0,1):
        row=check(im,i,"strong","flex","tail-only","small","single-mid")
        assert row==("mid","none","early",False,True,True)
        row=check(im,i,"strong","flex","mid-only","small","single-tail")
        assert row==("tail","none","early",False,True,True)
    print("36 matched native authority/physical paths + 4 fixed-window controls")
if __name__=="__main__":main()
