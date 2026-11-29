import ctypes as C
from fractions import Fraction as F
from rational import sin

def fn(z,n,p,r):
    f=getattr(z,n);f.argtypes=p;f.restype=r
    return f

def verify(s):
    z=C.CDLL("libz3.so.4")
    p=C.c_void_p
    cfg=fn(z,"Z3_mk_config",[],p)()
    ctx=fn(z,"Z3_mk_context",[p],p)(cfg)
    fn(z,"Z3_del_config",[p],None)(cfg)
    try:return fn(z,"Z3_eval_smtlib2_string",[p,C.c_char_p],C.c_char_p)(ctx,s.encode()).decode().strip()
    finally:fn(z,"Z3_del_context",[p],None)(ctx)

def q(x):
    x=F(x)
    s=f"(/ {abs(x.numerator)} {x.denominator})"
    return f"(- {s})" if x<0 else s

def point(t):
    return (1-t*t)/(1+t*t),sin(t)

def rotate(a,t):
    c,s=point(t);x,y=a
    return c*x-s*y,s*x+c*y

def fixture(L,n):
    a=L/2;h=a/n;s=h*h;A=(1+s/4)/2;eta=s*s/(3*128**2)
    centers=[a+(i+F(1,2))*h for i in range(n)]
    rows=[]
    for i,c in enumerate(centers):
        old=rotate((A,0),F(i+1,1000*n))
        ref=tuple(-r for r in rotate(old,c))
        rows.append((old,ref))
    for sign in (-1,1):
        rows.append(((0,sign*eta/2),(sign*(1-eta),0)))
    return a,centers,rows

def script(L,rows,a,unsafe=True,fix=None):
    out=["(set-option :timeout 3500)","(declare-const t Real)","(declare-const x Real)","(declare-const y Real)",
         "(define-fun d () Real (+ 1 (* t t)))","(define-fun c () Real (- 1 (* t t)))","(define-fun s () Real (* 2 t))",f"(assert (and (<= 0 t) (<= t {q(L)})))"]
    for (u,v),(j,k) in rows:
        X=f"(+ (* d (- x {q(j)})) (* c {q(u)}) (- (* s {q(v)})))"
        Y=f"(+ (* d (- y {q(k)})) (* s {q(u)}) (* c {q(v)}))"
        out.append(f"(assert (<= (+ (* {X} {X}) (* {Y} {Y})) (* d d)))")
    if unsafe:out.append(f"(assert (< (- (* x d) s) (* {q(-sin(a))} d)))")
    if fix is not None:out.append(f"(assert (and (= t {q(fix)}) (= x 0) (= y 0)))")
    return "\n".join(out+["(check-sat-using qfnra-nlsat)"])

if __name__=="__main__":
    L=F(1,10);n=4
    a,centers,rows=fixture(L,n)
    verdict=verify(script(L,rows,a))
    print("whole evidence direct projection",verdict,flush=True)
    assert verify(script(L,rows,a,unsafe=False,fix=0))=="sat"
    for i,t in enumerate(centers):
        assert verify(script(L,rows[:i]+rows[i+1:],a,fix=t))=="sat"
    print("zero pose feasible; all four explicit omission witnesses checked",flush=True)
