"""Strict installed-envelope comparison with unresolved joint evidence."""
from itertools import product
from random import Random
import json
from pathlib import Path

def row_signature(width, row):
    # A hard safety breach invalidates the claimed candidate envelope.
    safe,candidate,*baseline=row
    assert len(baseline)==width and all(x in (0,1) for x in row)
    bad=not safe or (not candidate and any(baseline))
    gains=sum(1<<j for j,b in enumerate(baseline) if candidate and not b)
    return bad,gains

def all_or(support):
    out=0
    for x in support:out|=x
    return out

def compositional(width, blocks):
    """Each block is complete joint support, and blocks certify product support."""
    assert width>0 and blocks and all(blocks)
    needed=(1<<width)-1
    unavoidables=[]
    reachable={0}
    valid_everywhere=True
    for block in blocks:
        items=tuple(tuple(row_signature(width,row) for row in completion) for completion in block)
        good=tuple(all_or(mask for bad,mask in q) for q in items if not any(bad for bad,_ in q))
        valid_everywhere=valid_everywhere and len(good)==len(items)
        forced=needed
        for x in good:forced&=x
        unavoidables.append(forced)
        reachable={a|b for a in reachable for b in good}
    can=needed in reachable
    must=valid_everywhere and all_or(unavoidables)==needed
    return "certain" if must else ("unresolved" if can else "ruled out")

def direct(width, blocks):
    verdicts=set()
    for completed in product(*blocks):
        rows=[r for block in completed for r in block]
        safe=all(r[0] for r in rows)
        cand={i for i,r in enumerate(rows) if r[1]}
        refs=[{i for i,r in enumerate(rows) if r[2+j]} for j in range(width)]
        verdicts.add(safe and all(ref<cand for ref in refs))
    return {frozenset({True}):"certain",frozenset({False}):"ruled out",
            frozenset({True,False}):"unresolved"}[frozenset(verdicts)]

def controls():
    rng=Random(341187)
    count=0
    for width,n in product((1,2,3), (1,2,3,4)):
        for _ in range(480):
            blocks=[tuple(tuple(tuple(rng.randrange(2) for _ in range(width+2))
                                for _ in range(rng.randint(1,3))) for _ in range(rng.randint(1,4)))
                    for _ in range(n)]
            assert compositional(width,blocks)==direct(width,blocks)
            count+=1
    # Greater count is not greater coverage: loses one, gains two.
    assert compositional(1, [(((1,0,1),(1,1,0),(1,1,0)),)])=="ruled out"
    # The two witnesses exist in alternate completions, not together.
    j=[(((1,1,1,0),),((1,1,0,1),))]
    assert compositional(2,j)=="ruled out"
    # Different case witnesses in one fixed completion suffice.
    assert compositional(2,[(((1,1,1,0),(1,1,0,1)),)])=="certain"
    # Splitting a shared baseline choice into independent case choices
    # wrongly makes both positives possible.
    paired=[(((1,1,1),(1,1,0)),((1,1,0),(1,1,1)),((1,1,0),(1,1,0)))]
    projected=[(((1,1,1),),((1,1,0),)),(((1,1,1),),((1,1,0),))]
    assert compositional(1,paired)=="certain" and compositional(1,projected)=="unresolved"
    return count

if __name__=="__main__":
    print(controls(),"product and coupled-block checks match explicit set inclusion")
    data=json.loads(Path(__file__).with_name("scope.json").read_text())
    for study in data["claims"]:
        width=len(study["comparator"])
        r=compositional(width,study["joint_blocks"])
        assert r==study["expected"]
        print(study["label"]+": "+r)
