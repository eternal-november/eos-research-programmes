from itertools import product
from pathlib import Path
from wire import Radio,plant
import tempfile,sys
SEP=((0,1),(0,2),(0,1))
AMB=((0,1),(1,2),(0,2))

def fault_prefix(obs,proposed,sw,domains):
    # Layered single-history model: has some feasible source path
    # remained after the observations at their actual cuts?
    prev={z:0 for z in domains}
    for votes in obs:
        require={i for i,b in votes if b!=proposed}
        nxt={}
        for d in domains:
            steps=[v+(d!=old) for old,v in prev.items()]
            if require<={d} and steps and min(steps)<=sw:nxt[d]=min(steps)
        prev=nxt
    return bool(prev)

def direct(obs,proposed,sw,domains):
    return any(sum(x!=y for x,y in zip(path,path[1:]))<=sw and
               all(all(i==d or v==proposed for i,v in q) for d,q in zip(path,obs))
               for path in product(domains,repeat=len(obs)))

def run(exe,shape,b,mask,cap,sw,sizes=(4,4,4)):
    with tempfile.TemporaryDirectory() as work:
        db=Path(work)/"separate_atlas.db"
        assert plant(db,"start")=="ready"
        old=plant(db,"apply",0,0,1,int(not b),"direct")
        truth=int(old[0]==0)
        assert truth==b
        n=Radio(exe,cap)
        try:
            prior=0; obs=[]
            for i,domains in enumerate(shape):
                t=.125+1.5*i
                report=b"R"*sizes[i];assert n.send(t,"Q","Base",report)==report;prior+=1
                received=[]
                for j,k in enumerate(domains):
                    message=bytes([truth^bool(mask&(1<<(2*i+j)))])
                    got=n.send(t+(j+1)/8,("A","B","C")[k],"Base",message)
                    if got is not None:received.append((k,got[0]))
                obs.append(tuple(received))
            dom=(None,0,1,2)
            a=tuple(i for i in (0,1) if fault_prefix(obs,i,sw,dom))
            d=tuple(i for i in (0,1) if direct(obs,i,sw,dom))
            assert a==d and truth in a and prior==3
            assert plant(db,"replace",1,3)=="replaced"
            assert abs(plant(db,"apply",1,1,1,0,"direct")[2])<=6
            last=plant(db,"apply",2,1,-1,0,"direct")
            assert last[:2]==[0,0] and abs(last[2])<=6
            # Remote output is positive only for a unique old outcome.
            decoded=a[0] if len(a)==1 else None
            return tuple(obs),decoded
        finally:n.close()

def masks(shape,sw):
    return sorted({mask for mask in range(64)
            if any(sum(x!=y for x,y in zip(s,s[1:]))<=sw and
                  all(not mask&(1<<(2*t+j)) or s[t]==d
                      for t,p in enumerate(shape) for j,d in enumerate(p))
                   for s in product((None,0,1,2),repeat=len(shape)))})

def main(exe):
    count=0
    for shape in (SEP,AMB):
        for cap in (5,6):
            outputs=[set(),set()]
            for b,mask in product((0,1),masks(shape,1)):
                obs,reply=run(exe,shape,b,mask,cap,1)
                assert reply in (None,b)
                outputs[b].add(obs)
                count+=1
            assert bool(outputs[0]&outputs[1])==(shape==AMB or cap==5)
    print(f"{count} native schedule/fault paths; all three owed deliveries retained and the brake stop completes")
    print("AB,AC,AB covers the one-switch envelope when both reports fit; AB,BC,AC has an exact ambiguous pair")
    print("equal per-cut fault caps and traffic; a missing second report removes the separation")

if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
