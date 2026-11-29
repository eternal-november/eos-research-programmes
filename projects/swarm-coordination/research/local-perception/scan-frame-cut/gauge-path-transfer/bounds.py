from dataclasses import dataclass,replace
from fractions import Fraction as F
import random
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

@dataclass(frozen=True)
class Edge:
    name:str
    a:str
    b:str
    lo:int
    hi:int
    valid_through:int=3

def arcs(edges):
    for e in edges:
        yield e.a,e.b,e.hi,e.name
        yield e.b,e.a,-e.lo,e.name

def paths(vertices,edges,src):
    d={v:(None,()) for v in vertices}
    if src is None:
        d={v:(0,()) for v in vertices}
    else:
        d[src]=(0,())
    es=list(arcs(edges))
    for _ in vertices:
        update=False
        for a,b,w,key in es:
            da,pa=d[a]
            db,pb=d[b]
            if da is not None and (db is None or da+w<db):
                d[b]=(da+w,(*pa,key))
                update=True
        if not update:return d
    return None

def envelope(v,e,a,b):
    if paths(v,e,None) is None:return "inconsistent"
    d,p=paths(v,e,a)[b]
    r,q=paths(v,e,b)[a]
    return (None if r is None else -r),d,p,q

def resolve(edges,cut):
    # Endpoint names are already authenticated gauge incarnations in this fixture.
    out={e.name:e for e in edges if e.valid_through>=cut}
    assert len(out)==sum(e.valid_through>=cut for e in edges)
    return out

def inherits(witness,old,new):
    return all(k in new and new[k]==old[k] for k in witness)

def lp(v,e,a,b):
    obj=[(1 if x==b else -1 if x==a else 0) for x in v]
    c=[];rhs=[]
    for i,j,w,_ in arcs(e):
        c.append([(1 if x==j else 0)-(1 if x==i else 0) for x in v]);rhs.append(w)
    A=csr_matrix(c) if c else None
    settings=dict(A_ub=A,b_ub=rhs if c else None,bounds=[(None,None)]*len(v),method="highs")
    pair=[linprog([sign*x for x in obj],**settings) for sign in (1,-1)]
    assert all(x.status in (0,2,3) for x in pair)
    if any(x.status==2 for x in pair):
        assert all(x.status==2 for x in pair)
        return "inconsistent"
    return tuple(None if x.status==3 else round(x.fun*sign) for x,sign in zip(pair,(1,-1)))

def atan_interval(q,n=8):
    assert 0<=q<=1 and n%2==0
    below=sum(((-1)**k*q**(2*k+1)/F(2*k+1) for k in range(n)),F(0))
    return below,below+q**(2*n+1)/F(2*n+1)

def interval_admissions(lo,hi):
    # Fixed consumer threshold in tangent coordinates is bracketed by #1072.
    # The two rational atan certificates avoid any floating-point boundary use.
    qgood,qbad=F(83200913,10**9),F(83200920,10**9)
    def safe_rational(t):
        a=2*t*t/(1+t*t)
        b=F(3,5)-2*t/(1+t*t)
        s=a*a+b*b
        return b*b*(1-s)<=F(81,100)*s
    assert safe_rational(qgood) and not safe_rational(qbad)
    a0,_=atan_interval(qgood)
    _,b1=atan_interval(qbad)
    if F(hi,1000)<=2*a0 and lo>=0:return True
    if F(hi,1000)>2*b1 and lo>=0:return False
    return None

def main():
    V="A B C H I".split()
    E=[
      Edge("ab","A","B",20,90),Edge("bc","B","C",20,90),
      Edge("ah","A","H",10,30),Edge("hc","H","C",100,120),
      Edge("ai","A","I",30,50),Edge("ic","I","C",80,100),
    ]
    def report(label,E,V=V):
        x=envelope(V,E,"A","C"); y=lp(V,E,"A","C")
        assert (x if isinstance(x,str) else x[:2])==y,(x,y)
        if isinstance(x,str):print(label,x);return x
        lo,hi,p,_=x
        print(label,(lo,hi),p,interval_admissions(lo,hi) if lo is not None and hi is not None else "withhold")
        return x
    both=report("qualified redundant bridges",E)
    assert both[:2]==(110,150)
    selected=both[2][0]
    one=[e for e in E if e.name!=selected]
    fresh=report("one selected bridge expired",one)
    assert fresh[:2]==(110,150)
    assert not inherits(both[2],resolve(E,3),resolve(one,3))
    assert inherits(fresh[2],resolve(E,3),resolve(one,3))
    # I2 here is a new gauge incarnation, not the project I2 track.
    exp=[replace(e,valid_through=2) if e.name=="hc" else
         replace(e,a="I2") if e.name=="ic" else e for e in E]
    exp=[e for e in exp if e.valid_through>=3]
    assert report("expiry plus supplier gauge substitution",exp,V+["I2"])[:2]==(40,180)
    assert all(k in resolve(exp,3) for k in fresh[2]) # IDs alone say it survived
    assert not inherits(fresh[2],resolve(E,3),resolve(exp,3))
    t=F(9,100); x,y=F(-901,1000),F(-7,200)
    a=2*t*t/(1+t*t); b=F(3,5)-2*t/(1+t*t)
    assert all((x+sig*a)**2+(y-sig*b)**2<=1 for sig in (-1,1))
    assert 3+x<F(21,10)
    l,h=atan_interval(t)
    assert F(40,1000)<2*l<=2*h<F(180,1000)
    assert report("missing bridge entirely",E[:1])[:2]==(None,None)
    assert report("inconsistent extra observation",E+[Edge("bad","A","C",151,160)])=="inconsistent"

    rng=random.Random(8124)
    nvalid=bad=0
    for i in range(320):
        E=[]; scale=rng.randrange(2,8);V=[str(x) for x in range(scale)]
        truth={v:rng.randrange(-200,200) for v in V}
        for j in range(rng.randrange(0,scale*3)):
            a,b=rng.sample(V,2); t=truth[b]-truth[a]
            u=rng.randrange(0,14);w=rng.randrange(0,14)
            E.append(Edge(str(j),a,b,t-u,t+w))
        if i%4==0 and E:
            k=E[0]; E.append(replace(k,name="clash",lo=k.hi+1,hi=k.hi+2))
        a,b=rng.sample(V,2)
        p=envelope(V,E,a,b); q=lp(V,E,a,b)
        assert (p if isinstance(p,str) else p[:2])==q,(p,q)
        if isinstance(p,str):bad+=1
        else:nvalid+=1
    print(nvalid,"feasible",bad,"inconsistent; exact graph solver vs direct LP")
if __name__=="__main__":main()
