"""Sections of declared primitive tests, then reflection on actual native rows."""
from itertools import product
from pathlib import Path
import json

def mask(r,m,a,h):
    return r if h else r&m&a

def output(r,m,a,h):
    candidates=mask(r,m,a,h)
    if not candidates:return (0,-1,0)
    k=0 if candidates&1 else 1
    return (2 if h else 1,k,0 if h else 1)

def delivered(r,m,a,h):
    return bool(mask(r,m,a,h))

def profiles(test,domains,i):
    probes=list(product(*(d for j,d in enumerate(domains) if j!=i)))
    return {value:tuple(test(*(other[:i]+(value,)+other[i:])) for other in probes)
            for value in domains[i]}

def count(test,domains,i):
    return len(set(profiles(test,domains,i).values()))

def run(path):
    rows=[json.loads(line) for line in Path(path).read_text().splitlines()]
    domains=(range(4),range(4),range(4),(False,True))
    fields=("radio","motion","grant","settled")
    structures={}
    for row in rows:
        w=tuple(row[n] for n in fields)
        kind,k,tick=output(*w)
        assert (kind,k,tick)==(row["actual"],row["chosen"],row["tick_change"])
        base=row["pre"][0]
        wanted=None if kind==0 else row["old"] if kind==2 else [base+1,k,2,k+1]
        assert row["result"]==wanted
        assert row["q_tx"]==(4 if kind else 0)
        structures.setdefault(w,row)
    # Image coverage of each component, not assumption of coverage of
    # their Cartesian product. C computed after a declared probe list.
    projection=[set(w[i] for w in structures) for i in range(4)]
    assert projection==[set(d) for d in domains]
    assert len(structures)==96 and len(rows)==384
    print("native reflection (kind, actor, tick and exact reply)",len(rows))
    print("component images",[len(d) for d in projection],
          "actual joint image",len(structures),"possible syntax",4**3*2)
    for h in (False,True):
       target=(range(4),range(4),range(4),(h,))
       actual=[w for w in structures if w[-1]==h]
       achieved=[{w[i] for w in actual} for i in range(4)]
       for title,test in (("delivery",delivered),("selected native continuation",output)):
           residual=[profiles(test,target,i) for i in range(4)]
           assert all({residual[i][v] for v in achieved[i]}==set(residual[i].values()) for i in range(4))
           print("historical" if h else "pending",title,
                   [len(set(r.values())) for r in residual], "attained class cover yes")
       assert achieved[1]==({0,2} if h else set(range(4)))
    # Historical target's motion mask has one residue for all previous
    # tests. Adding a genuinely new probe splits its target profile,
    # with no native witness for A-free in this source slice.
    target=(range(4),range(4),range(4),(True,))
    f=lambda r,m,a,h:(output(r,m,a,h),bool(m&1))
    new=profiles(f,target,1)
    assert len(set(new.values()))==2 and len({new[u] for u in (0,2)})==1
    print("new A-free probe historical target classes 2 native covered 1")
    bad=structures[(2,3,1,False)];good=structures[(2,3,2,False)]
    assert [bool(bad[f]) for f in fields[:3]]==[bool(good[f]) for f in fields[:3]]
    assert bool(bad["actual"])!=bool(good["actual"])
    # Match physically identical pre-state on actual A/B key relabel pair.
    by={tuple(row["case"]):row for row in rows}
    for t in by:
        old_id,*suffix=t
        if old_id!=0:continue
        x,y=by[t],by[(1,*suffix)]
        assert x["pre"]==y["pre"]
        if x["actual"]==1 and y["actual"]==2:
            assert x["result"]!=y["result"] and x["tick_change"]==1 and y["tick_change"]==0
            print("same first service and pre-state, actual successor adds a physical step only for fresh")
            break
    else:raise AssertionError("dependent successor discriminator not attained")
if __name__=="__main__":
    import sys
    run(sys.argv[1])
