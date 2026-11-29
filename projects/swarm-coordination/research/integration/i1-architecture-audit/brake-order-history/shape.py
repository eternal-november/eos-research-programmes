from itertools import product,permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys,json
from collections import defaultdict
from brake import step
from coordinator import plant

HERE=Path(__file__).resolve().parent
SCHEDULES=sorted(set(permutations((1,1,-1,-1))))
def histories(action):
    pp=[i for i,a in enumerate(action) if a==1]
    mm=[i for i,a in enumerate(action) if a==-1]
    return tuple(frozenset([p,m])-{None} for p,m in product([None,*pp],[None,*mm]))
def trace(action,loss):
    x=(1,1,0);out=[]
    for t,a in enumerate(action):
        x=step(x,a,t in loss,True);out.append(x)
    assert x[:2]==(0,0)
    return tuple(out)
def checked(action):
    g={}
    peak=0
    for loss in histories(action):
        path=trace(action,loss)
        g.setdefault(path[-1][2],set()).add(path)
        peak=max(peak,max(abs(n[2]) for n in path))
    return g,peak
def pulse(log,db,t,k,a,e,crash):
    r=subprocess.run([sys.executable,'-B',str(HERE/'coordinator.py'),*map(str,
        (log,db,t,k,a,int(e),'direct',int(crash)))],capture_output=True,text=True)
    assert r.returncode==(73 if crash else 0),(r.stderr,a)
    return None if crash else json.loads(r.stdout)
def replay(root,commands,loss,force=False):
    db=root/'plant'; log=root/'journal'; side=root/'other'
    root.mkdir()
    assert plant(db,'start')==plant(side,'start','side')=='ready'
    ideal=trace(commands,loss)
    for t,a in enumerate(commands):
        if t==1:
            assert plant(db,'replace',1,2 if force else 3)=='replaced'
            if force: assert plant(db,'apply',1,1,-1,0,'direct')==['denied']
            assert plant(side,'apply',0,0,1,0,'direct')==[0,0,-1,1]
        if t==2: assert plant(db,'replace',2,3)=='replaced'
        ret=pulse(log,db,t,min(t,2),a,t in loss,t<3)
        x,_=plant(db,'evaluate') # offline measurement after this committed native effect
        assert tuple(x[:3])==ideal[t] and x[3]==t+1
        if ret is not None:assert ret==x[:4]
    # Terminal witness is the final successful actuator response already
    # used for stop plus gap; no effect-history lookup is used to decode.
    if not force:
        g,_=checked(commands)
        if all(len(v)==1 for v in g.values()):
            assert next(iter(g[ret[2]]))==ideal
    return ret

metrics={}
for action in SCHEDULES:
    g,p=checked(action)
    dp=action.index(1,action.index(1)+1)-action.index(1)
    dm=action.index(-1,action.index(-1)+1)-action.index(-1)
    distinct=all(len(v)==1 for v in g.values())
    assert distinct==(dp!=dm)
    def radius(query):
        labels={x:{query(z) for z in v} for x,v in g.items()}
        if any(len(v)!=1 for v in labels.values()):return 0
        return min(abs(x-y) for x,p in labels.items() for y,q in labels.items() if p!=q)/2
    a,b=radius(lambda z:z),radius(lambda z:z[0])
    if distinct:assert a==1 and b==2
    metrics[action]=(distinct,p,a,b)
robust_min=min(v[1] for v in metrics.values())
assert robust_min==4
assert {a for a,v in metrics.items() if v[1]==robust_min}=={a for a,v in metrics.items() if v[0]}
assert [a for a in SCHEDULES if a[:2]==(1,1)]==[(1,1,-1,-1)]
assert metrics[(1,1,-1,-1)][:2]==(False,6)

with TemporaryDirectory() as tmp:
    d=Path(tmp)
    num=0
    for commands in SCHEDULES:
        for loss in histories(commands):
            replay(d/str(num),commands,loss)
            num+=1
    print('native schedules x profiles',num)
    x=replay(d/'guard1',(1,1,-1,-1),(0,2),True)
    y=replay(d/'guard2',(1,1,-1,-1),(1,3),True)
    assert x==y==[0,0,4,4]
    print('forced same-sign prefix aliases exact histories',x)
print('optimal robust peak',robust_min,'exact observable schedules',
      [a for a,v in metrics.items() if v[0]])
print('strict error radii on observable schedules: full physical trace <1, first result <2')
