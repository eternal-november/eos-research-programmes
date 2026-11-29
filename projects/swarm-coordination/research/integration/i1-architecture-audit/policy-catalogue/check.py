"""Run the original #964 procedure with a different admission backend."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))

import native
import search
import verify
from catalogue import Catalogue, Context, join, make, rekey

checks=set()

def adapter(mode,grade,limit=native.CUT):
    implementation=make(mode,grade,limit)
    def one(belief):
        actual=implementation(belief)
        assert actual==search.direct(belief,grade,mode,limit)
        assert actual==search.make(mode,grade,limit)(belief)
        checks.add((mode,limit,belief))
        return actual
    return one

def erase_delivered_grant(record):
    phase,speeds,grant,side=record
    return (phase,speeds,grant if phase!=2 else None,side)

def projected_candidates(belief,limit):
    rich=Catalogue(Context('primitive-brake-transfer-964','timely','declared',limit))
    poor=Catalogue(Context('primitive-brake-transfer-964','late','declared',limit))
    wanted=poor.joined(belief)
    got={new for old in rich.joined(belief)
         if (new:=rekey(old,erase_delivered_grant)) is not None}
    assert got==wanted

def hidden_cut():
    # All parameter values and transitions already belong to #964.
    b=native.start(False)
    timely=Catalogue(Context('primitive-brake-transfer-964','timely','declared',4))
    late=Catalogue(Context('primitive-brake-transfer-964','late','declared',4))
    assert {native.view(s,'timely') for s in b}=={native.view(s,'late') for s in b}
    assert timely.first(b)==(1,) and not late.first(b)
    assert timely.joined(b) and all(rekey(row,erase_delivered_grant) is None for row in timely.joined(b))
    by_history=[late.row(s,()) for s in b]
    assert all(by_history)
    naive=[{dict(t)[()] for t in row} for row in by_history]
    assert set.intersection(*naive)=={1}
    assert not join(*by_history)
    # Both histories see the same legal first action and same next reported
    # input. They require opposite second actions at that one visible prefix.
    menus=[]
    for s in b:
        pfx=((1,native.view(native.transitions(s,1,'declared')[0],'late')),)
        menus.append((pfx,{dict(t)[pfx] for t in late.row(s,())}))
    assert menus[0][0]==menus[1][0]
    assert {frozenset(x[1]) for x in menus}=={frozenset({-1}),frozenset({1})}
    print('First action agrees; the same later visible prefix requires opposite actions.')

def all_reachable():
    for mode,lost,limit in product(('timely','late'),(False,True),(3,4)):
        pending=[native.start(lost)]
        visited=set()
        f=adapter(mode,'declared',limit)
        while pending:
            b=pending.pop()
            if b in visited:continue
            visited.add(b)
            f(b)
            t=next(iter(b)).phase
            if t>limit or all(s.work==7 for s in b):continue
            for a in native.menu(t):
                pending.extend(search.advance(b,a,'declared',mode))

if __name__=='__main__':
    hidden_cut()
    all_reachable()
    projection={(limit,b) for _,limit,b in checks}
    for limit,b in projection:
        projected_candidates(b,limit)
    print(f'{len(projection)} source beliefs: transport under pure erasure equals re-enumeration.')
    verify.make=adapter  # Replace only the planner function, not source/execution.
    verify.main()
    print(f'{len(checks)} distinct source cells agree with the un-memoized direct planner.')
