from pathlib import Path
import sys,subprocess
from dataclasses import dataclass,replace
from itertools import product
P=Path(__file__).resolve().parent
R=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(R/"frozen"))
from typed import Fact,evidence,compile_index
_,_,_,N=compile_index(R/"frozen/census.tsv")

@dataclass(frozen=True)
class Supplier:
    world:int
    entity:int
    life:int
    mode:int
    action:str="velocity-setter"

@dataclass(frozen=True)
class Certificate:
    who:Supplier
    t0:int
    end:int
    usable:bool
    # Warrant refers to a stand-alone at-use check or a closed, scoped
    # interval. A matching key does not supply that warrant by itself.
    qualified:bool

def supports(cert,key,t):
    return cert is not None and cert.qualified and cert.who==key and cert.t0<=t<=cert.end and cert.usable

def main():
    raw=Path(sys.argv[2]).read_text().splitlines()
    rows=[tuple(map(int,r.split()[1:])) for r in raw]
    assert len(rows)==2 and all(r.startswith("birth ") for r in raw)
    (_,w,e,initial,_,_,late,d),(_,w2,e2,initial2,_,_,late2,d2)=rows
    assert (w,e,initial,late,d)==(w2,e2,initial2,late2,d2)
    arms=[]
    replay_rows=[]
    for split,w0,e0,g0,g,birth,late,other in rows:
        assert split==birth and g==g0+birth and not late and other!=e0
        for mode,live in product(range(2),repeat=2):
            if not (split or mode or live):continue
            old=Supplier(w0,e0,g0,0)
            now=Supplier(w0,e0,g,mode)
            for read in ("old","fresh","late","wrong-mode","visible-only"):
                i=len(arms)
                D={"result":(i,"old-effect",old,0,"local"),
                   "readpower":(i,"old-effect","local",2),
                   "coverage":(i,"new-effect",now,1),
                   "negative":(i,"new-effect",now,1),
                   "power":(i,"new-owner",now,2,2),
                   "footprint":(i,("command-slot",e0),(2,2)),
                   "exclusive":(i,"new-effect",("command-slot",e0),2)}
                facts=[Fact(p,x,p+"-fixture-proof") for p,x in D.items()]
                assert not evidence(N,"return-exact",D,facts)[0]
                assert not evidence(N,"perform-fresh",D,facts)[0]
                # Old cert's duration here is conditional on exact supplier
                # staying fixed; fixed in stable arms by the fixture.
                # Post-clear raw visibility is not an interval witness.
                if read=="old":c=Certificate(old,0,2,True,True)
                elif read=="fresh":c=Certificate(now,2,2,bool(live),True)
                elif read=="late":c=Certificate(now,3,3,bool(live),True)
                elif read=="wrong-mode":c=Certificate(replace(now,mode=now.mode+1),2,2,bool(live),True)
                else:c=Certificate(old,0,2,True,False)
                judgment=supports(c,now,2)
                exact=(read=="old" and now==old) or (read=="fresh" and bool(live))
                assert judgment==exact
                if judgment:assert live
                arms.append((split,mode,read,live,judgment))
                replay_rows.append(f"{i} {live}\n")
    c=subprocess.run([sys.executable,str(P/"dispatch.py"),str(R)],input="".join(replay_rows),text=True,capture_output=True,check=True)
    outputs={int(l.split()[0]):l.split()[1:] for l in c.stdout.splitlines()}
    assert len(outputs)==len(arms)
    for i,(split,mode,read,live,ok) in enumerate(arms):
        native=outputs[i]==["velocity:5.000000"]
        assert native==bool(live) and (not ok or native)
    assert len(arms)==35
    assert sum(1 for _,_,_,l,o in arms if o)==5
    assert sum(1 for _,_,k,l,o in arms if k=="old" and not l)==3
    print("same native numeric entity, world and clock; only the split arm emits birth before clearing")
    print("35 joined cases, 5 qualified setter promises; historical return unaffected")
    print("3 unsupported dispatches would pass reuse by equal numeric entity/world alone")
    print("stable scope, timely fresh capability, or withhold; same-life mode change can also invalidate")
if __name__=="__main__":main()
