import ctypes as C
from fractions import Fraction as F
def verify(s):
    z=C.CDLL("libz3.so.4")
    p=C.c_void_p
    def fn(n,args,r):
        f=getattr(z,n);f.argtypes=args;f.restype=r;return f
    cfg=fn("Z3_mk_config",[],p)()
    ctx=fn("Z3_mk_context",[p],p)(cfg)
    fn("Z3_del_config",[p],None)(cfg)
    try:return fn("Z3_eval_smtlib2_string",[p,C.c_char_p],C.c_char_p)(ctx,s.encode()).decode().strip()
    finally:fn("Z3_del_context",[p],None)(ctx)
def q(x):
    x=F(x)
    o=f"(/ {abs(x.numerator)} {x.denominator})"
    return f"(- {o})" if x<0 else o
def compare(pixels,relation):
    e=["(set-option :timeout 4500)","(declare-const t Real)","(declare-const d Real)","(declare-const X Real)","(declare-const Y Real)",
       "(define-fun p () Real (+ 1 (* t t)))","(define-fun c () Real (- 1 (* t t)))",
       "(define-fun s () Real (* 2 t))","(assert (> d (/ 1 10)))","(assert (and (<= 0 t) (<= t (/ 1 10))))"]
    e.append(f"(assert {relation})")
    for k,(u,v) in pixels.items():
        i=int(k);a,b=F(-1 if i<2 else 1,10),F(-1 if i%2==0 else 1,10)
        dep=f"(- (* d p) (* {q(a)} s))"
        for m,nu in [(u,f"(* 500 (+ (* X p) (* {q(a)} c)))"),(v,f"(* 500 (+ Y {q(b)}) p)")]:
            lo=q(F(m)-F(1,2));hi=q(F(m)+F(1,2))
            e.append(f"(assert (and (<= (* {lo} {dep}) {nu}) (<= {nu} (* {hi} {dep}))))")
    return verify("\n".join(e+["(check-sat-using qfnra-nlsat)"]))
