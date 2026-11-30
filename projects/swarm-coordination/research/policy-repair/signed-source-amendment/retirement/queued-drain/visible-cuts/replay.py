"""Apply the scoped ideal/receipt test at a real simulated effect cut."""
from itertools import product
from collections import deque
from pathlib import Path
import sys,subprocess
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
from radio_io import Radio

def basis(vecs):
    p={}
    for x in vecs:
        while x:
            i=x.bit_length()-1
            if i not in p:p[i]=x;break
            x^=p[i]
    return set(p.values())
def dot(w,x):return (w&x).bit_count()%2
def classify(s,w):
    assert s
    a=min(s)
    return None if any(dot(w,d) for d in basis(x^a for x in s)) else dot(w,a)
def exact():
    n=0
    # Exhaust all forward relations on 4 ordered events, all legal
    # ideal intervals, and all Boolean-linear fork obligations.
    for v in range(1,5):
        e=[(i,j) for i in range(v) for j in range(i+1,v)]
        for m in range(1<<len(e)):
            E=[a for i,a in enumerate(e) if (m>>i)&1]
            ideals=[s for s in range(1<<v) if all(not (s>>j)&1 or (s>>i)&1 for i,j in E)]
            for lo,hi in product(ideals,repeat=2):
                if lo&~hi:continue
                I={i for i in ideals if not (lo&~i or i&~hi)}
                for w in range(1<<v):
                    brute={dot(w,x) for x in I}
                    a=classify(I,w)
                    b=None if (hi^lo)&w else dot(w,lo)
                    assert a==b==(next(iter(brute)) if len(brute)==1 else None)
                    n+=1
    # Non-affine supports may have fewer outcomes than their affine
    # span, so the fixed-length payload lower bound is image cardinality.
    S={0,1,2,4,8}
    assert len(basis(S))==4 and (len(S)-1).bit_length()==3
    print(n,'ideal-interval checks agree with full exact differences and query evaluation')

def plant(k,f,gated,executed,wire,held,bad=False):
    # executed counts flips before the one allowed fork. An enforced
    # decision gate removes the intermediate handle, not the edit itself.
    assert not gated or executed in (0,2)
    p=subprocess.Popen([HERE/'plant'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    r=Radio(4)
    def call(*a):
        print(*a,file=p.stdin,flush=True);return p.stdout.readline().strip()
    def pulse(i):
        assert call('edit' if i==0 else 'late',1,1)=='applied'
    try:
        print(k,f,file=p.stdin,flush=True)
        assert call('gate',gated)=='set'
        x,y=map(int,call('capture').split())
        assert r.send('.125','Side','B',bytes([x*4+y]))[2]==bytes([x*4+y])
        assert call('edit',0,0)=='applied'
        # Both pending admissions and their fence have identical payload.
        assert r.send('.250','A','B',b'F')[2]==b'F'
        for i in range(executed):pulse(i)
        assert call('held',held)==f'held {held}'
        support={0,3} if gated else {0,1,3}
        now=(f+executed)%2
        # The relay reads a cut-scoped source fact, not the evaluator's
        # hidden count. In this fixture it is the actuator's contact port.
        if wire:
            assert not held
            # The same paid reading is used for a locally available
            # direct comparator; once spent it cannot be used twice.
            read=int(call('probe'));assert read==now
            pay=r.send('.375','C','B',bytes([read]))[2]
        else:
            pay=r.send('.375','C','B',bytes([now]),True)[2];assert pay is None
        a=classify(support,3)
        assert a==(0 if gated else None)
        choice=f if bad else pay[0] if pay is not None else f^a if a is not None else None
        if choice is None:result='owed'
        else:result=call('inspect',choice)
        assert result==('owed' if choice is None else 'complete' if choice==now else 'blocked')
        for i in range(executed,2):pulse(i)
        assert call('side')=='sampled'
        assert r.send('.5','Side','B',b'G')[:3]==(1,1,b'G')
        assert r.rx_local('B')==3+wire
        return result
    finally:p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close();r.close()
def negative_gate():
    P=subprocess.run([HERE/'plant'],input='0 0\ngate 1\nedit 0 0\nedit 1 1\nprobe\ninspect 0\nlate 1 1\ninspect 0\n',text=True,capture_output=True,check=True)
    assert P.stdout.splitlines()==['set','applied','applied','hidden','hidden','applied','complete']

def main():
    exact()
    negative_gate()
    n=ok=0
    for k,f,gated,s,mode in product(range(4),range(2),range(2),range(3),range(3)):
        if gated and s==1:continue
        z=plant(k,f,gated,s,int(mode==2),int(mode==0))
        assert z==('complete' if gated or mode==2 else 'owed')
        n+=1;ok+=z=='complete'
    assert plant(0,0,0,1,0,1,True)=='blocked'
    print(n,'native cut scenarios;',ok,'complete the inspection; independent diagnostics all finish')
    print('Even final parity does not justify a fork at a permitted odd intermediate cut')
if __name__=='__main__':main()
