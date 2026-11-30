"""One radio observation constrains a real two-body guide maneuver."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import subprocess,sys
from guide import compile_spec
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
from radio_io import Radio

MODES=('plus','minus')

def analytic(reveal,L):
    h=L-6
    if not 0<=h<=1 or not 0<=reveal<=(1+h)/2:return None
    y=max(0,reveal-h)
    pref=[(F(0),F(0),F(6))]
    if reveal>0:pref.append((reveal,reveal,6+y))
    out={}
    for m in MODES:
        seq=list(pref)
        if reveal<1:seq.append((F(1),F(1),6+y+(-1 if m=='plus' else 1)*(1-reveal)))
        seq.append((F(3),F(1),F(4 if m=='plus' else 8)))
        out[m]=seq
    return out

def native(mode,L,reveal,method,radio):
    existing=Radio(1)
    # The evaluator has the true guide orientation. The chooser's only
    # mode-bearing input is the permitted native callback below.
    wire=bytes([1+MODES.index(mode)])
    decision=None
    try:
        if radio=='busy':assert existing.send('.125','P','Far',b'X')[:3]==(1,1,b'X')
        t=str(float(reveal))
        if radio!='late':
            grant=existing.send(t,'P','B',wire,radio=='lost')
            decision=grant[2]
        seqs=analytic(reveal,L) if method=='closed' else compile_spec(reveal,F(3),L)
        predicted=None if decision is None or seqs is None else MODES[decision[0]-1]
        # Same safe fallback for an unqualified or untimely role; do not
        # infer anything from the evaluator's installed face.
        chosen=[(0,0,6),(1,1,7),(3,1,7)] if predicted is None else seqs[predicted]
        if radio=='late':
            assert existing.send(str(float(reveal+F(1,32))),'P','B',wire)[:3]==(1,1,wire)
        p=subprocess.Popen([HERE/'guide_plant',mode,str(float(L))],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        for path in chosen[1:]:
            print(*map(lambda v:str(float(v)),path),file=p.stdin,flush=True)
            actual=tuple(map(float,p.stdout.readline().split()))
            assert actual[:3]==tuple(map(float,path));assert actual[3]>.28 and actual[4]<=L+1e-9
        p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close()
        assert next(a for t,a,_ in chosen if t==1)==1
        assert existing.send('3.25','Side','Far',b'G')[:3]==(1,1,b'G')
        return predicted,chosen[-1],tuple(existing.tape)
    finally:existing.close()

def main():
    n=0
    for mode,q,i,r in product(MODES,range(5),range(1,17),('timely','late','lost','busy')):
        L=6+F(q,4);tau=F(i,16)
        ref=compile_spec(tau,F(3),L)
        fast=analytic(tau,L)
        assert bool(ref)==bool(fast)
        # Executes both analytic and exact graph-derived decisions with
        # the same actuator and radio; compare service and wire, not paths.
        if tau not in (F(1,2),F(5,8),F(3,4),F(13,16),F(1)):continue
        ans=native(mode,L,tau,'closed',r);b=native(mode,L,tau,'graph',r)
        assert ans==b
        assert bool(ans[0])==(r=='timely' and tau<=(1+(L-6))/2)
        n+=2
    print(n,'matched native physical/radio runs; alternate frontiers have the same service')
    print('same endpoints and deployed length do not choose winding; missing or late cue still permits old traverse')
    print('a narrower guide allowance tightens the latest actionable observation')
if __name__=='__main__':main()
