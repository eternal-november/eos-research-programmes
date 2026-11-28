"""Calibrated source-scope theorem versus an actual incremental named SMT checker."""
from dataclasses import dataclass
from itertools import product
from z3_native import Session,version

@dataclass(frozen=True)
class Edit:
    tag:str
    h:int
    phase:int=0
    shift:int=0
    target_shift:int=0
    receiver:str="current"
    pairing:str="keep"

edits=(
 Edit("aligned",35),
 Edit("rebase",35,shift=2,target_shift=2),
 Edit("partial-forward",35,shift=2),
 Edit("partial-delay",35,shift=-2),
 Edit("safe-sampler",35,phase=1),
 Edit("unsafe-sampler",36,phase=1),
 Edit("new-owner-no-grant",35,receiver="other"),
 Edit("joint-swap",35,pairing="both"),
 Edit("coupling-broken",35,pairing="one"),
)

def crossing(h,d,p):
    return p+4*(-((d+p-h)//4))
# Physical driver cannot act before arm=8; h,offsets here make every
# threshold later than that, independently checked in direct enumeration.
def sides(a,b):
    return (a<=32 and b<=32,a>48 and b>48)
def project(a,b,old_b,old_side,grant):
    return (grant and min(a,b)>=24 and max(a,b)<=72 and any(sides(a,b)),
            grant and b==old_b,
            grant and sides(a,b)==old_side)
def image(e,d,ea,eb):
    db={8:-16,-16:8}[d]
    if e.pairing=="keep":a,b=d,d
    elif e.pairing=="one":a,b=d,db
    else:a,b=db,db
    return crossing(e.h,a+ea,0),crossing(e.h+e.target_shift,b+eb+e.shift,e.phase)

def numeric(e):
    shape=dict()
    for d,ea,eb in product((8,-16),range(-2,3),range(-2,3)):
        oa,ob=crossing(e.h,d+ea,0),crossing(e.h,d+eb,0)
        a,b=image(e,d,ea,eb)
        assert min(a,b,oa,ob)>=8
        result=project(a,b,ob,sides(oa,ob),e.receiver=="current")
        shape[d,ea,eb]=result
    return tuple(all(row[i] for row in shape.values()) for i in range(3)), shape

def smt():
    t="""
(declare-const d Int)
(declare-const ea Int)
(declare-const eb Int)
(assert (or (= d 8) (= d (- 16))))
(assert (and (<= (- 2) ea) (<= ea 2) (<= (- 2) eb) (<= eb 2)))
(define-fun sample ((h Int) (d Int) (p Int)) Int
 (+ p (* 4 (- (div (- (+ (- h d) (- p))) 4)))))
(define-fun early ((a Int) (b Int)) Bool (and (<= a 32) (<= b 32)))
(define-fun late ((a Int) (b Int)) Bool (and (< 48 a) (< 48 b)))
(define-fun other ((d Int)) Int (ite (= d 8) (- 16) 8))
"""
    names=[]
    for i,e in enumerate(edits):
        a="d" if e.pairing!="both" else "(other d)"
        b="d" if e.pairing=="keep" else "(other d)"
        t+=f"""
(define-fun oa{i} () Int (sample {e.h} (+ d ea) 0))
(define-fun ob{i} () Int (sample {e.h} (+ d eb) 0))
(define-fun a{i} () Int (sample {e.h} (+ {a} ea) 0))
(define-fun b{i} () Int (sample {e.h+e.target_shift} (+ {b} eb {e.shift}) {e.phase}))
"""
        props=[
          f"(and (<= 24 a{i}) (<= a{i} 72) (<= 24 b{i}) (<= b{i} 72) (or (early a{i} b{i}) (late a{i} b{i})))",
          f"(= b{i} ob{i})",
          f"(and (= (early a{i} b{i}) (early oa{i} ob{i})) (= (late a{i} b{i}) (late oa{i} ob{i})))"
        ]
        row=[]
        for j,prop in enumerate(props):
            name=f"test_{i}_{j}"
            if e.receiver!="current":prop="false"
            t+=f"(declare-const {name} Bool)\n(assert (=> {name} (not {prop})))\n"
            row.append(name)
        names.append(row)
    return Session(t),names

def identity_certificate():
    proof=Session("""
(declare-const h Int)
(declare-const d Int)
(declare-const k Int)
(declare-const p Int)
(define-fun sample ((h Int) (d Int) (p Int)) Int
 (+ p (* 4 (- (div (- (+ (- h d) (- p))) 4)))))
(assert (not (= (sample h d p) (sample (+ h k) (+ d k) p))))
""")
    assert not proof.plain()
    assert proof.calls==1
    proof.close()

def factored(e):
    lawful=e.receiver=="current"
    stamped=True
    bundle=True
    stableSide=True
    evaluations=0
    for d in (8,-16):
        flip={8:-16,-16:8}[d]
        x=flip if e.pairing=="both" else d
        y=d if e.pairing=="keep" else flip
        # Active declared product of local errors WITHIN the named
        # common-phase case, never a product of those joint cases.
        lowA,hiA=crossing(e.h,x+2,0),crossing(e.h,x-2,0)
        lowB,hiB=crossing(e.h+e.target_shift,y+e.shift+2,e.phase),crossing(e.h+e.target_shift,y+e.shift-2,e.phase)
        evaluations+=4
        early=hiA<=32 and hiB<=32
        late=lowA>48 and lowB>48
        bundle &= min(lowA,lowB)>=24 and max(hiA,hiB)<=72 and (early or late)
        stableSide &= (early,late)==(d==8,d==-16)
        for v in range(-2,3):
            stamped &= crossing(e.h,d+v,0)==crossing(e.h+e.target_shift,y+e.shift+v,e.phase)
            evaluations+=2
    return tuple(lawful and q for q in (bundle,stamped,stableSide)),evaluations

def reuse(e):
    # Apply a proved typing rule only when the actual edit meets it.
    # The fully direct baseline is explicitly allowed the identical
    # normal form and authorized source witness.
    identity=(e.pairing=="keep" and e.phase==0 and e.shift==e.target_shift and e.receiver=="current")
    bundle_rename=(e.pairing=="both" and e.phase==0 and e.shift==e.target_shift and e.receiver=="current")
    if identity:return {0,1,2}
    if bundle_rename:return {0}
    return set()

def main():
    identity_certificate()
    s,names=smt()
    expected=((1,1,1),(1,1,1),(0,0,0),(1,0,1),(1,0,1),(0,0,0),(0,0,0),(1,0,0),(0,0,0))
    for e,tests,want in zip(edits,names,expected):
        assert numeric(Edit("predecessor",e.h))[0]==(True,True,True)
        verify, shape=numeric(e)
        direct,direct_work=factored(e)
        matched=tuple(not s.at(tag) for tag in tests)
        assert verify==matched==want==direct,(e,verify,matched,want,direct)
        keep=reuse(e)
        assert all(verify[k] for k in keep)
        print(e.tag,"".join(str(int(b)) for b in verify),"qualified cached",len(keep))
    assert s.calls==27
    s.close()
    # Run the operational receipt path, which consumes the same qualified
    # rule in both architectures. Full diagnostic verifier above is separate.
    v,labels=smt()
    skips=0
    for e,t,want in zip(edits,labels,expected):
        reused=reuse(e)
        out=tuple(True if i in reused else not v.at(q) for i,q in enumerate(t))
        assert out==want
        skips+=len(reused)
    assert skips==7 and v.calls==20
    v.close()
    print("z3 version",version().decode(),"diagnostic queries 27","shared typed-rule skips 7","unrelated launches 0")

if __name__=="__main__":main()
