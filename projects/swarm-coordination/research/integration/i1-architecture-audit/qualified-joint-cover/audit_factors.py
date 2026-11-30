"""Check exact joins against the two declared source families."""
from contextlib import closing
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import factors as F
from round_trip import Mode,raw
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R/'brake-source/inputs'))
from plant import op as plant

def warehouse():
    names=('late','shared','long','prior','ready','returned','charged')
    source=[]
    for late,shared,long in product((False,True),repeat=3):
        m=Mode(True,1740,not shared,late,long)
        who,n,ready,rx=raw(5,4,m,0)
        prior=rx-4-int(n!='-')
        source.append((late,shared,long,prior,ready,int(n!='-'),rx))
    bags=[('late','prior','ready'),('late','shared','prior'),('late','long','ready'),
          ('prior','ready','returned','charged')]
    t=F.install(names,source,bags,[(0,1),(0,2),(0,3)])
    for values in product((None,False,True),repeat=3):
        selection={k:v for k,v in zip(('late','shared','long'),values) if v is not None}
        rows=[dict(zip(names,r)) for r in source]
        rows=[r for r in rows if all(r[k]==v for k,v in selection.items())]
        assert t.bound(selection,{1:lambda r:r['prior'],2:lambda r:r['ready'],3:lambda r:4})==(
               len(rows),max(4+r['prior']+r['ready'] for r in rows))
        assert t.bound(selection,{3:lambda r:r['charged']})==(len(rows),max(r['charged'] for r in rows))
        assert t.bound(selection,{3:lambda r:-r['returned']})==(len(rows),-min(r['returned'] for r in rows))
    assert t.bound({'shared':True,'late':False},{1:lambda r:r['prior'],2:lambda r:r['ready'],3:lambda r:4})==(2,6)
    assert t.bound({'shared':False,'late':False},{1:lambda r:r['prior'],2:lambda r:r['ready'],3:lambda r:4})==(2,5)
    assert t.bound({'shared':False,'late':False},{3:lambda r:-r['returned']})[1]==-1
    assert t.bound({'late':True},{3:lambda r:-r['returned']})[1]==0
    return len(source)

def brake():
    names=('restriction','capture','gap','archive','first')
    rows=set()
    with TemporaryDirectory() as root:
        root=Path(root)
        for forced,capture,ep,em in product((False,True),(False,True),(None,0,1),(None,0,1)):
            p=root/str(len(rows))
            # Include two scoped supports, with and without the later joint loss.
            assert plant(p,'start',[])=='ready'
            nums={1:0,-1:0}
            pulses=(1,1,-1,-1) if forced else (1,-1,-1,1)
            for t,a in enumerate(pulses):
                if t==1:assert plant(p,'replace',['1',str(2 if forced else 3)])=='replaced'
                if t==2:assert plant(p,'replace',['2','3'])=='replaced'
                lost=nums[a]==(ep if a==1 else em)
                r=plant(p,'apply',list(map(str,(t,min(t,2),a,int(lost),'direct'))))
                nums[a]+=1
                assert r[-1]==t+1
                if t==0:first=plant(p,'observe',[])[2]
            assert r[:2]==[0,0]
            row=(forced,capture,r[2],first if capture else -1,first)
            # Multiple admissible physical histories may induce one row in
            # these declared queries; resource/actuation queries are not implied.
            rows.add(row)
            p.unlink()
    shelves=[('restriction','capture','gap','archive'),('gap','archive','first')]
    narrow={r for r in rows if not r[0] or r[1]}
    # Candidate marginal cover may invent support after changed authority.
    a=F.Tree([F.project(names,rows,s) for s in shelves],[(0,1)])
    assert a.reduce()[0]>len(rows) and not a.qualify(names,rows)
    exact=[('restriction','capture','gap','archive'),('restriction','gap','archive','first')]
    positive=F.install(names,narrow,exact,[(0,1)])
    widened=F.install(names,rows,exact,[(0,1)])
    assert positive.reduce()[0]==len(narrow) and widened.reduce()[0]==len(rows)
    def unresolved(t,s):
        groups={r[:4] for r in s}
        return [g for g in groups if t.bound(dict(zip(names,g)),{1:lambda r:r['first']})[1]
                   !=-t.bound(dict(zip(names,g)),{1:lambda r:-r['first']})[1]]
    assert not unresolved(positive,narrow)
    misses=unresolved(widened,rows)
    assert misses and all(a and not b and d==-1 for a,b,c,d in misses)
    return len(narrow),len(rows)

def checks():
    # Pairwise compatibility does not certify a triple support. This
    # innocent chain loses an independently scoped endpoint correlation.
    names=('a','b','c');full={(0,0,0),(0,1,0),(1,0,1),(1,1,1)}
    try:F.install(names,full,[('a','b'),('b','c')],[(0,1)])
    except ValueError as e:assert str(e)=="lossy source cover"
    else:raise AssertionError("invented histories")
    try:F.Tree([F.R(('a','b'),frozenset({(0,0)})),F.R(('b','c'),frozenset({(0,0)})),
                F.R(('a','c'),frozenset({(0,0)}))],[(0,1),(1,2)])
    except ValueError as e:assert str(e)=="not running intersection"
    else:raise AssertionError("unsupported tree")
    many=[F.R((f'x{j}',),frozenset({(0,),(1,)})) for j in range(32)]
    assert F.Tree(many,[(0,j) for j in range(1,32)]).reduce()==(2**32,0)

def main():
    checks()
    w=warehouse()
    b,c=brake()
    assert w==8 and b<c
    print("Verified tree covers against measured broker charges and actual brake source outcomes.")
    print("The projected cover fails when it makes a different clock or authority dependency disappear.")
    print("Conditioned maximum debit and exact old-result distinguishability checked without enumerating the join.")
    print("Hiding the later joint brake loss would wrongly certify the old audit; no whole-controller or I1 closure.")
if __name__=="__main__":main()
