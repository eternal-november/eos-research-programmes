"""Exact continuous rational cut certificate on an ideal annular guide."""
import itertools
from collections import deque
from fractions import Fraction as F

D=F(2);C=F(12);A0=F(0);B0=F(6)

def bounds(modes,length):
    return max(D,C-length if 'minus' in modes else D),min(C-D,length if 'plus' in modes else C-D)

def bellman(edges):
    # x_v <= x_u + g. Potentials constructed independently of profile.
    nodes={p for a,b,_ in edges for p in (a,b)}
    value={s:F(0) for s in nodes}
    for _ in nodes:
        change=False
        for u,v,g in edges:
            if value[v]>value[u]+g:
                value[v]=value[u]+g;change=True
        if not change:return {s:x-value['zero'] for s,x in value.items()}
    return None

def arc_sample(v):
    return {'plus':('plus',),'minus':('minus',),'shared':('plus','minus')}[v]

def compile_spec(reveal,T=F(3),length=F(13,2),worlds=('plus','minus')):
    assert 0<=reveal<=T and T>=1
    cuts=sorted({F(0),F(1),reveal,T})
    es=[]
    def key(m,i,t):return ('shared' if t<=reveal else m,i,t)
    def upper(a,b,g):es.append((a,b,g))
    def fixed(a,x):upper('zero',a,x);upper(a,'zero',-x)
    for m in worlds:
        fixed(key(m,0,0),A0);fixed(key(m,1,0),B0)
        fixed(key(m,0,1),F(1));fixed(key(m,0,T),F(1))
        fixed(key(m,1,T),F(4 if m=='plus' else 8))
        for t in cuts:
            a,b=key(m,0,t),key(m,1,t)
            l,u=bounds((m,),length)
            upper(a,b,u);upper(b,a,-l)
        for s,t in zip(cuts,cuts[1:]):
            for i in range(2):
                a,b=key(m,i,s),key(m,i,t)
                upper(a,b,t-s);upper(b,a,t-s)
    cert=bellman(es)
    if cert is None:return None
    sol={m:[(t,cert[key(m,0,t)],cert[key(m,1,t)]) for t in cuts] for m in worlds}
    for m,pts in sol.items():
        assert pts[0]==(0,0,6) and next(a for t,a,_ in pts if t==1)==1 and pts[-1][1]==1
        assert pts[-1][2]==(4 if m=='plus' else 8)
        l,u=bounds((m,),length)
        assert all(l<=b-a<=u for _,a,b in pts)
        assert all(max(abs(b-a),abs(d-c))<=t-s for (s,a,c),(t,b,d) in zip(pts,pts[1:]))
    return sol

def direct(ret,T,l,H):
    # Completely independent finite integer-lattice forward dynamic
    # program, including both possible post-reveal laws, for quarter cuts.
    # Here positions are in H subunits per arc length.
    Cn=12*H;d=2*H;upper=int(l*H)
    def nexts(z,t,modes):
        a,b=z
        for u in (a-1,a,a+1):
            if t in (H,T) and u!=H:continue
            for v in (b-1,b,b+1):
                if not d<=v-u<=Cn-d:continue
                if 'plus' in modes and v-u>upper:continue
                if 'minus' in modes and Cn-v+u>upper:continue
                yield u,v
    def go(z,s,m):
        prev={z};final=(H,(4 if m=='plus' else 8)*H)
        for t in range(s+1,T+1):
            prev={v for z0 in prev for v in nexts(z0,t,(m,))}
        return final in prev
    advance={(0,6*H)}
    for t in range(1,ret+1):
        advance={v for z in advance for v in nexts(z,t,('plus','minus'))}
    return any(all(go(z,ret,m) for m in ('plus','minus')) for z in advance)

def main():
    n=0;H=4
    for t,l,r in itertools.product(range(11,15),range(24,29),range(0,13)):
        if r>t:continue
        d=direct(r,t,F(l,H),H)
        assert d==bool(compile_spec(F(r,H),F(t,H),F(l,H))),(r,t,l,d);n+=1
    assert compile_spec(F(3,4)) and compile_spec(F(13,16)) is None
    print(n,'exact grid comparison schedules agree with continuous endpoint constraints')
    print('with old encoder traverse due at cut one, the latest common wind reveal is three quarters, not one')
if __name__=='__main__':main()
