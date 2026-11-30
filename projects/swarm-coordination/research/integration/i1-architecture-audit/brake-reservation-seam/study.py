"""Compile a reservation decision once, then use only current source receipts."""
from fractions import Fraction as F
from itertools import product,combinations
from dataclasses import dataclass
from pathlib import Path
import json,subprocess
from tempfile import TemporaryDirectory
from episode import Step,close,cells,serialized

ROOT=Path(__file__).resolve().parent
CUT=1632
d=F(17,64); horizon=F(11,8); gamma=F(1,32); limit=F(5,8); e=F(1,5000)
SOURCES={'strong':F(1),'reduced':F(31,32)}
GAPS={'tail':((d,horizon-gamma),),'early':((d,F(1)),(1+gamma,horizon))}
PERM={'flex':('early','tail'),'early-only':('early',)}
SCORE=("settled",7)

def advance(v):return v*d-d*d/4,v-d/2
def moments(q,g):
    h=F(0)
    for l,r in GAPS[g]:
        used=min(r-l,q);q-=used
        h+=(l-d)*used+used*used/2
    assert q==0
    return h
def bounds(profile,optimistic=False):
    states=[advance(v) for v in (SOURCES[profile],F(1,3))]
    off=-e if optimistic else e
    return tuple((v+off,limit-x-off) for x,v in states)
def verified(profile,g,oracle=False,optimistic=False):
    vals=bounds(profile,optimistic)
    q=sum(x[0] for x in vals)
    if q>sum(r-l for l,r in GAPS[g]):return False
    if oracle:
        # Independent all-subset decision rather than optimized sorted prefix.
        ss=[s for k in (1,2) for s in combinations(vals,k)]
    else:
        vals=sorted(vals,key=lambda p:p[1]/p[0])
        ss=[vals[:i] for i in (1,2)]
    return all(sum(b for p,b in s)>=moments(sum(p for p,b in s),g) for s in ss)

@dataclass(frozen=True)
class World:
    phase:int
    order:int
    profile:str
    permit:str
    work:int=0
    stopped:bool=False

class Source:
    CUT=2
    def menu(self,phase):return ('prior-pulse',) if phase==0 else ('early','tail')
    def view(self,s,kind):return ("pose-class",s.profile,s.permit) if s.phase==1 else SCORE
    def transitions(self,s,a,kind):
        if s.phase==0 and a=='prior-pulse':return (World(1,s.order,s.profile,s.permit),)
        if s.phase==1 and a in PERM[s.permit] and verified(s.profile,a):
            return (World(2,s.order,s.profile,s.permit,7),)
        return ()

def mint():
    k=Source()
    start=frozenset(World(0,i,p,g) for i,p,g in product((0,1),SOURCES,PERM)
                    if any(verified(p,a) for a in PERM[g]))
    tails={}
    for C in cells(k,start,'prior-pulse').values():
        s=next(iter(C))
        order=tuple(a for a in PERM[s.permit] if all(verified(x.profile,a) for x in C))
        assert order; a=order[0]
        tails[C]={C:Step(1,a,()),**{q:Step(2,'done',()) for q in cells(k,C,a).values()}}
    def verify(k,cell,tail):
        a=tail[cell].action
        assert set(tail)=={cell}|set(cells(k,cell,a).values())
        assert all(verified(x.profile,a,oracle=True) for x in cell)
    return close(k,start,{start:'prior-pulse'},1,tails,verify,'brake-reservation-source-qualification')

def qualify(line):
    kind,*body=line.split();assert kind=='sample'
    a=[F(v) for v in body[:4]]
    p=body[4]
    assert p in PERM and body[5]=="0"
    fits=[]
    for profile in SOURCES:
        for i in (0,1):
            pos,v=advance(SOURCES[profile]);o,w=advance(F(1,3))
            ideal=(pos,o,v,w) if i==0 else (o,pos,w,v)
            if all(abs(x-y)<=e-F(1,1000000) for x,y in zip(a,ideal)):
                fits.append((profile,i))
    if len(fits)!=1:return ("pose-class","unqualified",p)
    return ("pose-class",fits[0][0],p)

class Pipe:
    def __init__(self,cmd):
        self.process=subprocess.Popen(cmd,cwd=ROOT,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def send(self,x):print(x,file=self.process.stdin,flush=True)
    def read(self):
        a=self.process.stdout.readline();assert a
        return a
    def rpc(self,x):
        self.send(json.dumps(x));return json.loads(self.read())
    def close(self):
        self.process.stdin.close()
        assert self.process.wait(timeout=10)==0
        self.process.stdout.close()

def run(im,index,profile,permit,rebind,oracle):
    r=None
    if not oracle:
        r=Pipe(["python3","-B","serve_image.py"])
        assert r.rpc([serialized(im.scope,im.nodes).decode(),im.digest])==["ready"]
        assert r.rpc(["select",0])==["accepted","prior-pulse"]
    folder=TemporaryDirectory()
    ledger=Path(folder.name)/"authority"
    ledger.write_text(f"{permit} 0\n")
    p=Pipe([str(ROOT/"plant"),str(index),profile,str(CUT),str(ledger),
             "direct" if oracle else "ratio"])
    try:
        obs=qualify(p.read())
        assert obs==("pose-class",profile if profile in SOURCES else "unqualified",permit) # truth check only
        if oracle:
            choice=next((a for a in PERM[obs[2]] if obs[1] in SOURCES and verified(obs[1],a,oracle=True)),"none")
        else:
            z=r.rpc(["observe",1,obs])
            if z[0]=="accepted":
                status,choice=r.rpc(["select",1]);assert status=="accepted"
            else:choice="none"
        if rebind=="tighten":
            subprocess.run(["python3","-B","authority.py",str(ledger)],check=True)
            assert ledger.read_text()=="early-only 1\n"
        p.send(choice)
        word,at,epoch=p.read().split();at=int(at)
        assert int(epoch)==int(rebind=="tighten")
        held=word=="reserved"
        expected=(choice!="none" and (choice!="tail" or (permit=="flex" and rebind!="tighten")))
        assert held==expected and word in ("reserved","kept-original")
        assert at==(8448-192 if held and choice=="tail" else 6144)
        fx,l,u,steps=p.read().split()
        assert fx=="side-effect"
        _,_,fault,*states=p.read().split()
        measured=tuple(map(float,states))
        brake=max(measured[6:8])<3e-5
        side=abs(measured[-1]-1/32)<1e-6 and tuple(map(int,(l,u,steps)))==(at,at+192,192)
        clearance=int(fault)==-1
        assert side and (brake == (profile!="outside"))
        if r is not None and choice!="none":
            receipt=SCORE if held and clearance and brake and side else ("still-owed",)
            result=r.rpc(["observe",2,receipt])
            if held:assert result==["accepted",None] and r.rpc(["select",2])==["accepted","done"]
            else:assert result[0]=="refused"
        return choice,held,clearance,brake,side
    finally:
        if r is not None:r.close()
        p.close()
        folder.cleanup()

def main():
    assert not verified('strong','early',optimistic=True)
    assert verified('strong','tail') and verified('reduced','early')
    image=mint()
    print('fixed image nodes',len(image.nodes),'full box qualification',e)
    for p,g,s in product(SOURCES,PERM,("kept","tighten")):
        out=[run(image,i,p,g,s,q) for i,q in product((0,1),(False,True))]
        assert len(set(out))==1
        a=out[0]
        assert a[2]==(p=='reduced' or (g=='flex' and s=='kept'))
        print(p,g,s,*a)
    for i,q in product((0,1),(False,True)):
        assert run(image,i,"outside","flex","kept",q)==("none",False,False,False,True)
    print('36 actual matched civil executions incl out-of-aperture read; incumbent impulse retained')

if __name__=='__main__':main()
