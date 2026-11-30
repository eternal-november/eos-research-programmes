"""Anonymous bearing composition: preserve the actual common carrier."""
from itertools import product
from pathlib import Path
import subprocess, sys
from tempfile import TemporaryDirectory
import sqlite3
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'source'))
from radio_io import Radio
G=tuple(product(range(4),(0,1)))
E=(0,0); A={(0,0),(2,0)}  # certified old frame, ambiguous unoriented signed axis; no hand flip

def mul(x,y):return ((x[0]+(-1 if x[1] else 1)*y[0])%4,x[1]^y[1])
def image(t,axis):return (t[0]+(-1 if t[1] else 1)*axis)%4
def prod(X,Y):return {mul(x,y) for x,y in product(X,Y)}
def ray(axis,bearing):
    return {g for g in G if bearing is None or image(g,axis)==bearing}
def infer(x,y,bindings,old=A):
    # For unknown bindings, existentially consider every admitted live
    # occurrence. The foreign carrier has an unrestricted configuration.
    B=ray(0,x); C=ray(1,y)
    return set().union(*(prod(old,B&C if common else B) for common in bindings))
def exact(x,y,bindings,old=A):
    return {mul(a,b) for a,b,c,common in product(old,G,G,bindings)
            if (x is None or image(b,0)==x) and
               (y is None or image(c,1)==y) and (not common or b==c)}
def decision(V):
    bets={v[1] for v in V}
    return next(iter(bets)) if len(bets)==1 else None
def claim(ballot):
    assert len(ballot)==1
    with sqlite3.connect(ballot[0]) as c:
        c.execute('create table binding(rev integer primary key, same_carrier integer)')
        c.execute('insert into binding values (2,0)')

class Plant:
    def __init__(self,k,f):
        self.p=subprocess.Popen([ROOT/'plant'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        print(k,f,file=self.p.stdin,flush=True)
    def op(self,*a):
        print(*a,file=self.p.stdin,flush=True)
        return self.p.stdout.readline().strip()
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=2)==0;self.p.stdout.close()

def joined(k,flip,common,notice,delivery):
    r=Radio(4);main=Plant(k,flip);other=Plant(k,0)
    try:
        with TemporaryDirectory() as td:
            db=Path(td)/'bindings.sqlite'
            if common:
                with sqlite3.connect(db) as c:
                    c.execute('create table binding(rev integer primary key, same_carrier integer)')
                    c.execute('insert into binding values (1,1)')
            else:
                subprocess.run([sys.executable,'-B',__file__,'--rebind',str(db)],check=True)
            with sqlite3.connect(db) as c: rev,actually_common=c.execute('select * from binding').fetchone()
            # B and C generate readings from separate primitive scans; the C
            # address remains unchanged under a reassignment of the source.
            p=int(main.op('point',0)); q=int((main if actually_common else other).op('point',1))
            assert (p,q)==(image((k,flip),0),image((k,flip) if common else (k,0),1))
            B=r.send('.125','A','B',bytes([p]))
            C=r.send('.250','C','B',bytes([q]),not delivery)
            S=r.send('.375','P','B',bytes([rev]),not notice)
            assert B[2]==bytes([p]) and (C[2] is not None)==delivery and (S[2] is not None)==notice
            val=lambda x:None if x[2] is None else x[2][0]
            allowed=({1:True,2:False}[val(S)],) if S[2] else (False,True)
            V=infer(val(B),val(C),allowed); assert V==exact(val(B),val(C),allowed)
            orientation=decision(V)
            if orientation is None: observed=main.op('skip')
            else: observed=main.op('station',orientation)
            assert observed==('complete' if notice and common and delivery else 'owed')
            # Fixed old service and charge survive refusal: three one-byte
            # input events plus an independent actual diagnostic at cap 4.
            G=r.send('.5','Side','B',b'G')
            assert G[:3]==(1,1,b'G') and r.rx_local('B')==2+int(notice)+int(delivery)
            return (val(B),val(C)),observed,tuple(r.tape)
    finally:
        r.close();main.close();other.close()

def main():
    prior=ray(0,0); later=ray(1,1)
    bad=prod(A,prior)&prod(A,later)
    good=prod(A,prior&later)
    assert good==A and len(bad)==4 and decision(bad) is None and decision(good)==0
    # Noncommuting reflection stabilizers have a noncoset product:
    # identity, two reflections and a quarter-turn, but no half-turn.
    reflect_x=ray(0,0);reflect_diag={E,(1,1)}
    p=prod(reflect_x,reflect_diag)
    assert len(p)==4 and E in p and (2,0) not in p and prod(p,p)!=p
    n=0
    family=tuple([None,*range(4)])
    for x,y,bb,old in product(family,family,[(0,),(1,),(0,1)],(A,{E},set(G))):
        assert infer(x,y,bb,old)==exact(x,y,bb,old)
        n+=1
    runs=[]
    for k,flip,common,notice,delivery in product(range(4),(0,1),(0,1),(0,1),(0,1)):
        runs.append(joined(k,flip,common,notice,delivery))
    # Same raw bearings, same live address, and opposite actual branch.
    assert joined(0,0,1,0,1)[0]==joined(0,1,0,0,1)[0]==(0,1)
    for f in (0,1):
        q=Plant(0,f)
        try:
            assert q.op('station',0)==('complete' if f==0 else 'blocked')
        finally:q.close()
    assert sum(z[1]=='complete' for z in runs)==8
    print(n,'exact relation joins against full latent-frame replay')
    print('64 native paired/provenance schedules; 8 complete the new inspection, all deliver the old diagnostic')
    print('The same bearing pair through a rebound source no longer licenses the same fork')
    print('Projecting each clue separately loses a real authorization; forcing a fixed branch can consume the only attempt')
if __name__=='__main__':
    if '--rebind' in sys.argv:claim(sys.argv[2:])
    else:main()
