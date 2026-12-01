"""Exact conditional erasure profiles, finite model, pinned broker and rail."""
from itertools import product,combinations
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from radio_io import Radio

P=tuple(product((False,True),repeat=2)) # bool indicates delivered
W=tuple(product(range(2),repeat=2))
DELTA=3  # quarter units in the endpoint language

def traces(profiles,right_oracle):
    for p,(a,b) in product(profiles,W):
        y=(p if right_oracle else None,b,a if p[b] else None)
        yield a,b,y

def graph(profiles,right_oracle=False):
    # Arcs u->v bound x_v-x_u. Integer quarter units give an exact
    # integral potential when feasible; translation brings anchor to 0.
    keys={None}
    E=[]
    def le(x,y,c):
        keys.update((x,y));E.append((x,y,c))
    for a,b,w in traces(profiles,right_oracle):
        u=("u",a);v=("v",w)
        for x,lim in ((u,8),(v,6)):
            le(None,x,lim);le(x,None,lim)
        if a==b:le(v,u,-DELTA)
        else:le(u,v,-DELTA)
    d={x:0 for x in keys}
    for _ in keys:
        changed=False
        for x,y,c in E:
            if d[y]>d[x]+c:d[y]=d[x]+c;changed=True
        if not changed:return True
    return False

def brute(profiles,right_oracle=False):
    for left in product(range(-8,9),repeat=2):
        words={}
        for a,b,w in traces(profiles,right_oracle):
            lo,hi=words.get(w,(-6,6))
            if a==b:lo=max(lo,left[a]+DELTA)
            else:hi=min(hi,left[a]-DELTA)
            words[w]=(lo,hi)
        if all(lo<=hi for lo,hi in words.values()):return True
    return False

def exact_replay():
    n=0
    for k in range(1,5):
        for group in combinations(P,k):
            for oracle in (False,True):
                g=graph(group,oracle);assert g==brute(group,oracle)
                assert g==any(all(p[b] for p in group) for b in (0,1))
            n+=1
    assert not graph(((True,False),(False,True)),True)
    # Same-a paths cannot diverge until their notices. With endpoint
    # cap 2 and slope cap 2, independent direct difference constraints
    # reduce to two bounded differences that add to at least 4 delta.
    for q in range(17): # q=16(t-1), cap left ±32 in sixteenth units
        radius=2*(16-q)
        seen=any(u1-u0>=24 and v0-v1>=24 and
                 max(abs(u0-v0),abs(u1-v1))<=2*radius
                 for u0,u1 in product(range(-12,13),repeat=2)
                 for v0,v1 in ((u1,u0),))
        assert seen==(q<=10)
    return n

def drive(e,a,b,delay,mode):
    p=subprocess.Popen([str(ROOT/'rail'),"-32"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    radio=Radio(1)
    right_goal=0
    left_goal=12*(1 if a!=e else -1) if mode=="oracle" else 0
    release=0 if mode=="oracle" else 16
    charge=None
    try:
        for k in range(1,17):
            x=max(-(2*max(0,k-release)),min(2*max(0,k-release),left_goal))
            y=max(-(2*max(0,k-4)),min(2*max(0,k-4),right_goal))
            print(x,y,file=p.stdin,flush=True)
            if k==4:
                tag,xx,yy=p.stdout.readline().split()
                assert tag=="cut" and int(yy)==0
                # Authoritative native callback at one scheduled
                # transmission opportunity, no undelivered queue tail
                # in this fixture. The controller uses right's own view.
                tick=radio.send("1.25","C","J",bytes([a]),b==e)
                got=tick[2]
                assert bool(got)==(b!=e)
                local_erased=b if got is None else 1-b
                right_goal=0 if got is None else (24 if got[0]==b else -24)
                assert local_erased==e # audit only, not controller input
                if mode=="busy":assert radio.send("1.375","J","Side",b"O")[2]==b"O"
            if k==delay and mode in ("forward","lost","busy"):
                t=str(1+k/16)
                charge=radio.send(t,"J","A",bytes([local_erased]),mode=="lost")
                fwd=charge[2]
                if mode=="busy":assert fwd is None # same sender allowance
                if fwd and k<=10:
                    # Left reads only the qualified binary notice and its
                    # own a; no central world or right-command input.
                    release=k
                    left_goal=12*(1 if a!=fwd[0] else -1)
        tag,x,y,rejected=p.stdout.readline().split()
        assert tag=="done" and int(rejected)==0
        gap=80+int(y)-int(x)
        served=gap>=92 if a==b else gap<=68
        certified=mode=="oracle" or (mode=="forward" and delay<=10 and charge[2] is not None)
        if certified:assert served
        assert radio.send("2.04","B","Far",b"G")[2]==b"G"
        return certified,served,charge
    finally:
        radio.close()
        p.stdin.close();assert p.wait(timeout=4)==0

def main():
    n=exact_replay()
    checked=0
    regimes=(("oracle",10),("right-only",10),("forward",10),("forward",11),("lost",10),("busy",10))
    for (mode,d),e,(a,b) in product(regimes,range(2),W):
        certified,served,charge=drive(e,a,b,d,mode)
        assert certified==(mode=="oracle" or mode=="forward" and d==10)
        if not certified and b==e:assert not served
        if mode=="busy":assert charge[:2]==(0,0)
        if mode=="lost":assert charge[:2]==(1,0)
        if mode=="forward":
            assert charge[:2]==(1,1)
        checked+=1
    print(n,"delivery-profile families: graph and direct endpoint enumeration agree")
    print(checked,"rail and broker runs: exact last left notice cut 13/8")
    print("right-only notice fails; late, missing or sender-budget-blocked forward leaves new guarantee pending")
if __name__=="__main__":main()
