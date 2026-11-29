from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys,json
sys.path.insert(0,sys.argv[1])
from coordinator import plant,open_db
from plant import connect
from closure import close,projection,extend,possible_relative,qualification,Inconsistent

N=tuple("0ABC")
R=tuple("0AC")
ORDERS=(("front","A",2,10),("rear","A",-5,10))

def available(edges):
    for a,b,c in product(range(-1,2),repeat=3):
        dat=dict(zip(N,(0,a,b,c)))
        if all(dat[v]-dat[u]<=w for u,v,w in edges):yield dat

def observed(msg):
    base=[(x,y,1) for i in "ABC" for x,y in (("0",i),(i,"0"))]
    names={"A":("A","B"),"B":("B","C"),"X":("A","C")}
    for m in msg:
        if m=="-":continue
        kind,low,high=m
        u,v=names[kind]
        base.extend([(u,v,ord(high)-ord('4')),(v,u,ord('4')-ord(low))])
    return base

def brute(now,possible):
    r={next((key for key,era,a,b in ORDERS
             if a<=now+v[era]-v["C"]<b),None) for v in possible}
    return ("qualified",r.pop()) if len(r)==1 else ("uncertain",None)

def source(root,g,answer):
    p=root/"act";j=root/"co";d=root/"side"
    assert plant(p,"start")==plant(d,"start","side")=="ready"
    with connect(p) as db:db.execute("update plant set p=2,f=2")
    assert plant(p,"replace",1,2)=="replaced"
    native=Path(sys.argv[1])/"coordinator.py"
    q=run([sys.executable,"-B",str(native),str(j),str(p),"0","1","1","0","direct","1"])
    assert q.returncode==73
    with open_db(j) as db:assert db.execute("select count(*) from replies").fetchone()[0]==0
    assert plant(p,"replace",2,g)=="replaced"
    assert plant(d,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    actions={"front":(1,-1,-1),"rear":(-1,1,-1),None:(0,-1,0)}[answer]
    for t,a in enumerate(actions,1):
        if t==2:assert plant(p,"replace",3,3)=="replaced"
        ans=plant(p,"apply",t,2 if t==1 else 3,a,0,"direct")
        assert ans!=["denied"] and abs(ans[2])<=8
    assert (plant(p,"observe")[2:]==[0,0])==(answer is not None)

def abstract(lines):
    count=Counter();cases=set()
    for line in lines:
        *obs,A,B,X,D=line.split()
        *abc,cap,split,wide,spread,mangled,now=map(int,obs)
        a,b,c=abc
        assert D=="D42"
        edges=observed((A,B,X))
        feasible=list(available(edges))
        count["radio traces"]+=1
        try:
            C=close(N,edges)
        except Inconsistent:
            assert not feasible
            cases.add((2 if a>=0 else 1,"inconsistent",None))
            count["rejected conflicting cycle"]+=1
            continue
        truth=dict(zip(N,(0,*abc)))
        assert truth in feasible
        expect=brute(now,feasible)
        v=qualification(C,"C",now,ORDERS)
        assert v==expect
        # Exact projection is accomplished once at retirement; persisted
        # relation between A and C is not a new raw calibration.
        proj=projection(C,R)
        view=close(R,proj)
        assert qualification(view,"C",now,ORDERS)==v
        recovered=set()
        for l,r in product(range(-1,2),repeat=2):
            try: ext=extend(C,{"0":0,"A":l,"C":r})
            except Inconsistent:continue
            recovered.add((ext["A"],ext["C"]))
            assert ext in feasible
        assert recovered=={(w["A"],w["C"]) for w in feasible}
        # Two ordinary negative controls: keep only marginal clock bounds,
        # or throw away B's raw edges instead of marginalizing it.
        abs_only=close(R,[(u,v,x) for u,v,x in proj if "0" in (u,v)])
        drop=close(R,[(u,v,x) for u,v,x in edges if "B" not in (u,v)])
        exact=v[1] is not None
        for label,k in [("exact",C),("marginals",abs_only),("lost-middle",drop)]:
            out=qualification(k,"C",now,ORDERS)[1]
            if out is not None:assert out==("front" if a>=0 else "rear")
            count[(cap,spread,label)]+=out is not None
        if exact:assert v[1]==("front" if a>=0 else "rear")
        cases.add((2 if a>=0 else 1,v[0],v[1]))
    with TemporaryDirectory() as tmp:
        for i,(g,v,k) in enumerate(sorted(cases)):
            f=Path(tmp)/str(i);f.mkdir()
            source(f,g,k)
            print("plant",g,v,k,"side complete")
    for k,v in sorted((k,v) for k,v in count.items() if isinstance(k,tuple)):
        print("cap spread comparator",*k,v)
    for k,v in sorted((k,v) for k,v in count.items() if isinstance(k,str)):print(k,v)

if __name__=="__main__":
    with open(sys.argv[2]) as f:abstract(f)
