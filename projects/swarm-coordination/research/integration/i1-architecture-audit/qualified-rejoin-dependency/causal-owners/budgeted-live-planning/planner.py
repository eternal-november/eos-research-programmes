"""One actual candidate examination per granted work slice."""
import json,sys,os
from hashlib import sha256

def digest(x):return sha256(json.dumps(x,separators=(",",":"),sort_keys=True).encode()).hexdigest()

def feasible(snapshot,start):
    origin,target,cap,due=snapshot[:4]
    if not origin or not target or start>due:return False
    cost=1 if start==2 and origin==target else 0
    return cap-cost>=4

def loop():
    subject,fail=json.loads(next(sys.stdin))
    choices=[]
    t=iter((2,3))
    checked=0
    print("armed",flush=True)
    for line in sys.stdin:
        now=json.loads(line)
        assert now=="slice"
        if fail:os._exit(73)
        n=next(t)
        checked+=1
        valid=feasible(subject,n)
        if valid:choices.append(n)
        r={"work":checked,"done":checked==2}
        if valid:r["cert"]=[digest(subject),n]
        if r["done"]:r.update(bundle=digest(subject),cuts=choices)
        print(json.dumps(r),flush=True)
if __name__=="__main__":loop()
