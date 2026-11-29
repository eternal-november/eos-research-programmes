"""Source-owned sampled actuator; the only fresh gap read is explicit."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing
from itertools import product
import sqlite3,sys

source=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(source))
from coordinator import plant
from coupled import A,B,U,avail,choose,signs,trans
H=3

def setup(path,g):
    assert plant(path,"start")=="ready"
    with closing(sqlite3.connect(path)) as d:
        d.execute("update plant set g=? where slot=0",(g,))
        d.commit()

def qualified_gap(path,t):
    with closing(sqlite3.connect(path.as_uri()+"?mode=ro",uri=True)) as d:
        cut,g=d.execute("select slot,g from plant").fetchone()
    assert t==cut and g in (-1,1)
    return g

def trial(root,formula,world,mode,arm):
    path,side=root/"main",root/"side"
    setup(path,world[0]) # private authored initial gap
    assert plant(side,"start","side")=="ready"
    assert plant(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    # 'law' supplies the current configuration's entire declared support;
    # a past configuration grant never narrows this support.
    support=formula if mode=="law" else U
    reads=0
    bound=5 if mode=="relaxed" else 3
    belief=tuple((1,1,g,c) for g,c in support)
    began=False
    actions=[]
    gap=[]
    for t in range(H):
        authority=3 if avail(world[1],t) else 0
        assert plant(path,"replace",t+1,authority)=="replaced"
        slot,k,bits=plant(path,"lease")
        assert (slot,k)==(t,t+1)
        now=int(bool(bits))
        belief=tuple(z for z in belief if avail(z[3],t)==now)
        if (t==0 and mode=="read") or (t==1 and mode=="late"):
            g=qualified_gap(path,t)
            reads+=1
            belief=tuple(z for z in belief if z[2]==g)
        assert belief
        if arm=="direct":
            a=choose(H,t,-bound,bound,belief,now)
            a=0 if a is None else a
        elif began:
            p,f=belief[0][:2]
            a=(1 if p else -1 if f else 0) if now else 0
        else:
            feasible=signs(H,t,-bound,bound,tuple((z[2],z[3]) for z in belief))
            a=feasible[0] if feasible else 0
        raw=plant(path,"apply",t,k,a,0,"direct" if arm=="direct" else "core")
        assert raw[-1]==t+1 and abs(raw[2])<=bound
        # Do not give the policy a private g via the generic raw reply.
        # Its admitted read for g is the dedicated qualified_gap operation.
        gap.append(raw[2])
        actions.append(a)
        began=began or bool(a)
        belief=tuple(trans(z,a) for z in belief)
    observed=plant(path,"observe")
    assert observed[:2]==[H,H] and plant(side,"observe")[2:]==[0,0]
    is_done=observed[2:]==[0,0]
    assert is_done==(mode in ("law","read","relaxed"))
    return actions,gap,is_done,reads

def main():
    total=0
    for mode,(name,formula) in product(("law","read","late","unknown","relaxed"),(("A",A),("B",B))):
        for world in formula:
            out={}
            for arm in ("window","direct"):
                with TemporaryDirectory() as d:
                    out[arm]=trial(Path(d),formula,world,mode,arm)
            assert out["window"]==out["direct"]
            actions,gap,done,reads=out["window"]
            print(name,world,mode,actions,gap,"stop",int(done),"gap reads",reads,"side stop")
            total+=1
    print(total,'same-information paired native cases')
if __name__=="__main__":
    main()
