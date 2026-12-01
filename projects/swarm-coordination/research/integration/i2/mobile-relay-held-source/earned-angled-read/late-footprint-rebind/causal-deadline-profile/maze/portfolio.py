"""Compare per-world schedules to one observation-consistent finite policy."""
from ctypes import CDLL, c_char_p, c_void_p
from itertools import product
from compare import W,policies

Z=CDLL('libz3.so.4')
def bind(name,result,*args):
    f=getattr(Z,'Z3_'+name)
    f.restype=result
    f.argtypes=args
    return f
mkcfg=bind('mk_config',c_void_p)
delcfg=bind('del_config',None,c_void_p)
mkctx=bind('mk_context',c_void_p,c_void_p)
delctx=bind('del_context',None,c_void_p)
runz=bind('eval_smtlib2_string',c_char_p,c_void_p,c_char_p)
def solves(expr):
    c=mkcfg();ctx=mkctx(c);delcfg(c)
    try:r=runz(ctx,expr.encode()).decode().strip()
    finally:delctx(ctx)
    assert r in ('sat','unsat'),r
    return r=='sat'

def ite(c,x,y):return f'(ite {c} {x} {y})'
def eq(x,y):return f'(= {x} {y})'
def union(*a):return '(or '+' '.join(a)+')'
def intersection(*a):return '(and '+' '.join(a)+')'
INF=100

def independent(rows): # intentionally relax policy consistency, not physical actions
    each=[min(x) for x in zip(*rows)]
    return tuple(each)

def solve(D,info='causal',guard=False):
    """Independent encoding of ordered decisions; four copies of full trace."""
    assert info in ('causal','world')
    lines=['(set-logic QF_LIA)']
    # p0,p1: hold, detour, paid probe
    # p2: hold, detour, submit short, guarded offer (if enabled)
    # p3: hold, detour after a delivered qualified rejection
    for w in W:
        n=[f'{w}_{t}' for t in range(4)]
        for v in n:lines.append(f'(declare-const {v} Int)')
        for t,v in enumerate(n):
            domain=(0,1,2) if t<3 else (0,1)
            if t==2 and guard:domain+=(3,)
            if t==2 and w=='notice':domain=(0,1) # new epoch locally observed
            lines.append(f'(assert {union(*(eq(v,d) for d in domain))})')
        late_short=3 if w=='stable' else ite(eq(n[3],1),32,INF) if w=='denial' else INF
        choice2=ite(eq(n[2],0),INF,ite(eq(n[2],1),31,
                ite(eq(n[2],2),late_short,3 if w=='stable' else 31)))
        choice1=ite(eq(n[1],0),INF,ite(eq(n[1],1),30,choice2))
        outcome=ite(eq(n[0],0),INF,ite(eq(n[0],1),29,choice1))
        lines.append(f'(assert (<= {outcome} {D[W.index(w)]}))')
    if info=='causal':
        for t in (0,1):
            # The plant tables and measured rays do not yet distinguish any of these four histories.
            for w in W[1:]:lines.append(f'(assert {eq(f"stable_{t}",f"{w}_{t}")})')
        # No notice means identical qualified inputs for stable, denied-and-later,
        # and no-denial worlds; distinct source effects are allowed for same request.
        for w in ('denial','silent'):
            lines.append(f'(assert {eq("stable_2",f"{w}_2")})')
    return solves('\n'.join(lines+['(check-sat)']))

def main():
    # The old executable checked evaluator uses both sensing-first and
    # detour-first modes. Its exact independent finite policy reference
    # enumerates guard-free outcomes without the SMT encoding above.
    reference={tuple(INF if x is None else x for x in p)
               for p in policies(W,'start',40)}
    def pass_one(D):
        return any(all(x<=y for x,y in zip(p,D)) for p in reference)
    lo=independent(reference)
    assert lo==(3,29,29,29)
    assert solve(lo,'world') and not solve(lo)
    assert solve((3,31,31,31),'world')
    assert not solve((3,31,31,31))
    assert solve((3,31,31,31),guard=True)
    assert not solve(lo,guard=True)
    n=0
    for D in product((3,29,30,31,32,100),repeat=4):
        expected=pass_one(D)
        assert solve(D)==expected,D
        assert solve(D,'world')==all(x<=y for x,y in zip(lo,D)),D
        # The guarded offer is one newly qualified effective choice,
        # not another source of readings or a change to the scheduler.
        assert solve(D,guard=True)==(expected or all(x<=y for x,y in zip((3,31,31,31),D))),D
        n+=1
    print('1296 deadline vectors: direct shared-prefix SMT matches exact reject-only policy enumeration')
    print('per-world optimum (3,29,29,29) is not attainable by one local policy')
    print('one guarded route offer adds (3,31,31,31), not the per-world optimum')
if __name__=='__main__':main()
