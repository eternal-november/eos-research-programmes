from itertools import combinations,product
from pathlib import Path
import sys
base=Path(__file__).resolve().parent.parent/"inputs"
sys.path[:0]=[str(base),str(base/"policy")]
from lag_policy import action,symbol,step

def run(v,k,loss,missing=-1):
    actual=[(v,v,0)]
    base=actual[0]
    commands=[]
    sent=[]
    H=2*v+k
    peak=0
    for t in range(H):
        if t>=2:
            prev=t-2
            s=actual[prev]
            sig=step(s,commands[prev],False)[:2]!=actual[prev+1][:2]
            if sig:sent.append(t)
            base=step(base,commands[prev],sig and t!=missing)
            if missing<0:assert base==actual[prev+1]
        a=action(symbol(base[:2]),commands[-1] if commands else -1)
        commands.append(a)
        actual.append(step(actual[-1],a,t in loss))
        peak=max(peak,abs(actual[-1][2]))
    return actual[-1],peak,commands,sent

if __name__=="__main__":
    count=0
    for v,k in product(range(1,6),range(5)):
        H=2*v+k
        for n in range(k+1):
            for ls in combinations(range(H),n):
                f,g,a,marks=run(v,k,ls)
                count+=1
                assert len(marks)<=n and f[:2]==(0,0) and g<=2*k+2
    print(f"exception-only and equal-information full-state reconstruction agree on {count} finite cases")
    for e in range(5):
        f,g,a,marks=run(2,1,(e,),e+2)
        print(e,f,g,a,marks)
