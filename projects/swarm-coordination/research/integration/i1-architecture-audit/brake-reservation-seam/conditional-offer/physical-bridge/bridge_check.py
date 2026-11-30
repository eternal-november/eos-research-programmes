"""A nonzero, physically integrated, proof-transport pilot."""
from itertools import product,combinations
from tempfile import TemporaryDirectory
from pathlib import Path
from run import F,d,GAPS,ROOT,Pipe,mint,serialized,CUT,qualify
from parent_study import bounds
import subprocess

wait=F(1,128)
def exact(slot,active,optimistic=False):
    tail=((max(a,d+wait),b) for a,b in GAPS[slot] if b>d+wait)
    cal=tuple(tail)
    bb=bounds("strong",optimistic)
    d2=d+wait
    after=[]
    for i,(p,b) in enumerate(bb):
        accel=int(active and i==0)
        after.append((p-accel*wait,b-p*wait+accel*wait*wait/2))
    assert sum(p for p,_ in after)<=sum(v-u for u,v in cal), "capacity is not the discriminator"
    for k in (1,2):
        for subset in combinations(after,k):
            q=sum(p for p,_ in subset);need=F(0)
            for a,b in cal:
                use=min(b-a,q);q-=use;need+=(a-d2)*use+use*use/2
            assert q==0
            if sum(b for _,b in subset)<need:return False
    return True

def native(im,slot,lane,active,method):
    with TemporaryDirectory() as td:
        f=Path(td)/"state";f.write_text("flex 0\n")
        command=["python3","-B","serve_image.py"]
        r=Pipe(command)
        p=Pipe([str(ROOT/"plant"),str(lane),"strong",str(CUT),str(f),
                 method,"quiet","bridge" if active else "idle-control"])
        try:
            assert r.rpc([serialized(im.scope,im.nodes).decode(),im.digest])==["ready"]
            assert r.rpc(["select",0])==["accepted","prior-pulse"]
            receipt=qualify(p.read());assert receipt==("pose-class","strong","flex")
            assert r.rpc(["observe",1,receipt])==["accepted",None]
            status,offer=r.rpc(["select",1]);assert status=="accepted" and offer=="mid+tail"
            subprocess.run(["python3","-B","authority.py",str(f),slot+"-only"],check=True)
            p.send(offer)
            kind,t,u,v=p.read().split()
            assert kind=="progress" and int(t)==CUT+48
            assert abs(float(u)-float(wait)*active)<1e-5 and abs(float(v))<1e-7
            bound,chosen,actual,at,epoch,box=p.read().split()
            assert (bound,chosen,actual,epoch,box)==("bound",slot,slot,"1","1")
            fx,first,last,steps=p.read().split()
            assert (fx,int(first),int(last),int(steps))==("side-effect",int(at),int(at)+192,192)
            _,_,fault,*m=p.read().split()
            m=list(map(float,m))
            assert max(m[6:8])<3e-5 and abs(m[-1]-1/32)<1e-6
            ok=int(fault)<0;assert ok==active
            # Effectful idle arm is only a diagnostic that does not satisfy
            # the forward certificate. Never supply a positive receipt.
            result=r.rpc(["observe",2,("settled",7,slot) if ok else ("owed",)])
            assert (result[0]=="accepted")==active
            if ok:assert r.rpc(["select",2])==["accepted","done"]
        finally:
            p.close();r.close()

if __name__=="__main__":
    for slot in ("mid","tail"):
        assert exact(slot,True)
        assert not exact(slot,False,optimistic=True)
    im=mint()
    for args in product(("mid","tail"),(0,1),(False,True),("direct","ratio")):native(im,*args)
    print("nonzero wait 1/128: exact forward bridge passes both windows, favorable idle fails both")
    print("16 matched actual physical runs; authorized incumbent timing and impulse survive")
