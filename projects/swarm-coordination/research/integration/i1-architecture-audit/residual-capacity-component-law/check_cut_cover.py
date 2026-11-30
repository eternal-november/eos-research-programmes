from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from subprocess import run
from contextlib import closing
import sys,json,sqlite3
from cut_cover import certificate,direct

R=Path(__file__).resolve().parent
def call(db,op,*args):
    q=run([sys.executable,"-B",str(R/"capacity_owner.py"),str(db),op,*map(str,args)],capture_output=True,text=True)
    if q.returncode in (83,84):assert not q.stdout and not q.stderr;return q.returncode
    assert not q.returncode,q.stderr
    return json.loads(q.stdout)

def trial(p,g,crash,want):
    decided,n,m=certificate(g)
    assert bool(decided)==want
    names=sorted({o for o,c in g}); slots=sorted(set.union(*g.values()))
    allowed=sorted((o,c,q) for (o,c),qs in g.items() for q in qs)
    assert call(p,"start",json.dumps(([(o,f"exact/{o}") for o in names],slots,allowed)))=="ready"
    if decided is None:
        # Union of locally valid certificates is not a qualified source reservation.
        blind=[(o,c,sorted(qs)[0]) for (o,c),qs in g.items()]
        assert call(p,"close",json.dumps(blind))=="incompatible reservation"
    assert call(p,"diagnostic")=="paid"
    assert call(p,"close",json.dumps([(o,c,t) for (o,c),t in (decided or {}).items()]))=="closed and rebound"
    assert call(p,"submit-fresh")=="new intake closed"
    assert call(p,"clock",3)=="advanced"
    if decided:
        for o,exits in zip(names,crash):
            assert call(p,"apply",o,3,decided[o,3],exits)==(83 if exits=="before" else 84)
            if exits=="before":
                assert call(p,"apply",o,3,decided[o,3],"none")=="credit spent"
        assert call(p,"clock",4)=="advanced"
        for o,exits in zip(names,crash):
            if exits=="before":
                assert call(p,"apply",o,4,decided[o,4],"none")==["committed",f"exact/{o}",4]
            assert call(p,"apply",o,4,decided[o,4],"none")==["old receipt",f"exact/{o}",4 if exits=="before" else 3]
    else:
        for o in names:
            assert call(p,"apply",o,3,next(iter(g[o,3])),"none")=="no reservation"
    with closing(sqlite3.connect(p.as_uri()+"?mode=ro",uri=True)) as n:
        assert n.execute("select * from route").fetchone()==("new",2,1)
        assert n.execute("select * from diagnostic").fetchall()==[("independent",2)]
        assert n.execute("select count(*) from results").fetchone()[0]==(len(names) if want else 0)
        assert n.execute("select count(*) from used").fetchone()[0]==(len(names)+crash.count("before") if want else 0)

def build(domains):
    return {(o,t):{f"{t}/{q}" for q in ds} for (o,t),ds in
       zip(product(("A","B"),(3,4)),domains)}

def coupling():
    pairs={"A":{("3/0","4/1"),("3/1","4/0")},"B":{("3/1","4/1")}}
    projected={(o,t):{row[t-3] for row in support} for o,support in pairs.items() for t in (3,4)}
    # Independently projecting away the first attempt invents an
    # A retry that does not follow the actually required A first slot.
    assert certificate(projected)[0] is not None
    assert not any(len(set(a+b))==4 for a,b in product(pairs["A"],pairs["B"]))

def main():
    coupling()
    count=0
    for domains in product(({0},{1},{0,1}), repeat=4):
        g=build(domains)
        a,_,_=certificate(g)
        b=direct(g)
        assert (a is None)==(b is None)
        if a is not None:
            assert len(set(a.values()))==len(g) and all(q in g[d] for d,q in a.items())
        count+=1
    assert count==81
    # Both duties separately have a slot, but their actual retry capacity
    # intersects on the same token. Independent proofs would over-admit.
    protected=build(({0},{0},{1},{1}))
    conflict=build(({0},{0},{1},{0}))
    assert all(certificate({d:s for d,s in conflict.items() if d[0]==o})[0] for o in ("A","B"))
    with TemporaryDirectory() as d:
        for i,ends in enumerate(product(("before","after"),repeat=2)):
            trial(Path(d)/f"yes-{i}",protected,ends,True)
            trial(Path(d)/f"no-{i}",conflict,ends,False)
    for n in (16,128,1024):
        # Fixed real distinct tokens support independent comparison blocks;
        # each token must be identified before the locality claim applies.
        g={(o,t):{f"{t}/{o//2}/0",f"{t}/{o//2}/1"} for o,t in product(range(n),(3,4))}
        a,check,bs=certificate(g)
        assert len(a)==2*n and max(bs)==2 and check<=6*n
    print("81 exact allocation models agree with whole-support enumeration; eight actual worker/crash trials match.")
    print("The rebind and independent report still settle when two locally valid duties require the same retry credit.")
    print("Decoupled resource scopes retain both source effects across both commit outcomes, without repeating either.")
    print("Disconnected covers reassemble exactly; bounded component size bounds checked work after qualification.")
    print("If the first attempt changes the lawful retry slots, separate marginals can invent a false full floor.")
if __name__=="__main__":main()
