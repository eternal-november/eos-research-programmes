"""Held-in probe: pre-capture record and post-capture link changes (civil inspection)."""
from collections import deque
from functools import cache
from itertools import combinations,product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from radio_io import Radio
from bifurcation import back
from world import Q,R,E,base,edge,xy,walls,block,panel,mask
A,B=(0,0),(0,4)
DEADLINE,HOLD=22,43
P=(( (0,0),(1,0) ),( (0,2),(0,3) ),( (1,2),(1,3) ))
U,V,W,X=(0,2),(0,3),(1,4),(0,5)
GEOM=frozenset(q for q in back(A,(),B) if q!=A and not block(q,B,walls,Q(0))
               and sum((i-j)**2 for i,j in zip(xy(q),xy(B)))<=25)
LOSSES=(frozenset(),frozenset({U}),frozenset({U,V}),frozenset({U,W}),frozenset({U,X}))
BOTH=(0,1,2)
SINGLE=(3,)
MASK=tuple(map(mask,P))+(frozenset(),)

@cache
def choose(worlds,loss,cut=DEADLINE,end=HOLD):
    out=back(A,(),B)
    stops=back(A,frozenset().union(*(MASK[x] for x in worlds)),B)
    return min(((out[q]+1+stops[q],out[q],q) for q in GEOM-loss
                if q in out and q in stops and out[q]+1<=cut and out[q]+1+stops[q]<=end),default=None)

@cache
def direct(worlds,loss,cut=DEADLINE,end=HOLD):
    # Independently time-expand a joint deterministic information state.
    # Before custody all worlds have identical motion and any contact permits
    # the same message; afterward the fixture supplies no new topology cue.
    def advance(xs,phase):
        return xs|{b for a in xs for b in base[a] if b!=B and
                    (not phase or all(edge(a,b) not in MASK[w] for w in worlds))}
    t=0;states={A};best=None
    while t<cut:
        for q in states & (GEOM-loss):
            z={q};u=t+1
            while A not in z and u<end:
                z=advance(z,True);u+=1
            if A in z:
                now=(u,t,q)
                best=min(best,now) if best else now
        states=advance(states,False);t+=1
    return best

def compile_partition(contexts,k):
    # Test all deterministic encoders, not just a favored two-block partition.
    for words in product(range(k),repeat=3):
        fibers={label:tuple(w for w,s in enumerate(words) if s==label) for label in set(words)}
        if all(choose(f,c) for f in fibers.values() for c in contexts):
            return words,fibers
    return None

def route(a,b,mask_):
    q=[a];d=back(b,mask_,B)
    while q[-1]!=b:
        u=q[-1]
        q.append(min(v for v in base[u] if d.get(v)==d[u]-1 and edge(u,v) not in mask_))
    return tuple(q)

def native(w,context,worlds,drop_cue=False,pretend=(),background=BOTH):
    r=Radio(1)
    with TemporaryDirectory() as td:
        db=Path(td)/"custody.sqlite"
        try:
            with sqlite3.connect(db) as c:
                c.executescript("create table receipt(id text primary key,contact text not null);"
                                "create table panel(which int not null default -1 check(which in(-1,0,1,2,3)));"
                                "insert into panel values(-1);"
                                "create trigger on_panel before update on panel when old.which!=-1 or"
                                " not exists(select * from receipt where id='Q') begin"
                                " select raise(abort,'unacknowledged or repeated effect');end;")
                try:c.execute("update panel set which=?",(w,))
                except sqlite3.IntegrityError:pass
                else:raise AssertionError("unqualified panel change")
            assert r.send("0.125","A","J",b"Q")[:3]==(1,1,b"Q")
            chosen=worlds or background
            if worlds is not None and len(worlds)<3:
                assert w in worlds
                word=bytes([sum(1<<x for x in worlds)]) # test representative, still one byte
                heard=r.send("2","C","J",word,drop_cue)[2]
                chosen=tuple(i for i in range(4) if heard and heard[0]&(1<<i)) or BOTH
            best=choose(chosen,context)
            assert best==direct(chosen,context)
            if not best and pretend:
                best=choose(tuple(pretend),frozenset())
            observed=None;finished=None
            if best:
                end,t,q=best
                trace=route(A,q,())
                assert t==len(trace)-1
                assert all(not block(a,b,walls,R) for a,b in zip(trace,trace[1:]))
                receipt=r.send(str(3+t+.125),"J","B",b"Q",q in context)[2]
                if receipt==b"Q":
                    assert r.send(str(4+t+.125),"B","J",b"K")[2]==b"K"
                    with sqlite3.connect(db) as c:
                        c.execute("insert into receipt values ('Q',?)",(str(q),))
                        c.execute("update panel set which=?",(w,))
                        assert c.execute("select which from panel").fetchone()==(w,)
                    assert w in chosen  # not passed to the route decoder
                    union=frozenset().union(*(MASK[z] for z in chosen))
                    seq=route(q,A,union)
                    scene=walls+((panel(P[w]),) if w<3 else ())
                    assert all(not block(a,b,scene,R) for a,b in zip(seq,seq[1:]))
                    finished=t+len(seq)
                    assert finished==end and finished<=HOLD
                    observed=q
                else:
                    with sqlite3.connect(db) as c:
                        assert c.execute("select count(*) from receipt").fetchone()==(0,)
                        assert c.execute("select which from panel").fetchone()==(-1,)
                    retreat=route(q,A,())
                    assert t+len(retreat)<=HOLD
                    assert all(not block(a,b,walls,R) for a,b in zip(retreat,retreat[1:]))
            assert r.send("50","Side","Far",b"G")[:3]==(1,1,b"G")
            return observed,finished
        finally:r.close()

def main():
    assert GEOM=={U,V,W,X}
    n=0
    for c in LOSSES:
        for size in range(1,4):
            for ws in combinations(BOTH,size):
                for cut,hold in product(range(5,24),range(12,46)):
                    assert choose(ws,c,cut,hold)==direct(ws,c,cut,hold)
                    n+=1
    assert choose(BOTH,LOSSES[0])==(13,6,U)
    assert choose(SINGLE,LOSSES[1])==(15,7,V)
    assert not choose(BOTH,LOSSES[1])
    assert [choose(z,LOSSES[1]) for z in combinations(BOTH,2)]==[(15,7,W),(15,7,V),(43,21,X)]
    for c in LOSSES[2:]:
        assert compile_partition((c,),2)
        assert not compile_partition((c,),1)
    assert not compile_partition(LOSSES[2:],2)
    uniform=compile_partition(LOSSES[2:],3)
    assert uniform and len(uniform[1])==3
    for j,c in enumerate(LOSSES[1:]):
        words,fs=compile_partition((c,),2)
        for w in BOTH:
            assert native(w,c,fs[words[w]])[0] is not None
            assert native(w,c,(w,))[0] is not None
            assert native(w,c,fs[words[w]],True)==(None,None)
            assert native(w,c,None,False,BOTH)==(None,None) # attempted dead contact never changes panel
    for w in BOTH:assert native(w,LOSSES[0],None)==(U,13)
    assert native(3,LOSSES[1],None,background=SINGLE)==(V,15)
    assert native(3,LOSSES[0],None,background=SINGLE)==(U,13)
    print(n,"matched finite causal-cut decisions")
    print("53 native smoke/compound/rejected traces; independent report always delivered")
    print("every pair shares a contact after U loss; admitting all three does not")
    print("context-specific encoders 2 labels; a single encoder before all three amended losses needs 3")

if __name__=="__main__":main()
