"""Adapter of the #956 actuator-owned motion and observer, without its coordinator policy."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys,json
from itertools import product
from stack import *
from collections import Counter
src=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(src))
from brake import step
from coordinator import plant,open_db
CAP=4
SUB='formation'
def issue(p,log,t,scope,cmd,erased,kill,arm="core"):
    out=run([sys.executable,'-B',str(src/'coordinator.py'),*map(str,(log,p,t,scope,cmd,int(erased),arm,int(kill)))],
            capture_output=True,text=True)
    assert out.returncode==(73 if kill else 0),(out.stderr,out.stdout)
    return None if kill else json.loads(out.stdout)

def prefix(erasure):
    v=(1,1,0);trail=[v]
    for n,a in enumerate((1,-1)):
        v=step(v,a,n==erasure,True)
        trail.append(v)
    return trail

def receipt_candidate(trail,a):
    end=step(trail[-1],a,False,True)
    safe=max(abs(x[2]) for x in (*trail,end))<=CAP
    return safe, Proof(SUB,'terminal',('bounded-stop',)) if end[:2]==(0,0) else None

class Adapter:
    side_at=None
    def __init__(self,p,log,visible,kill,arm):
        self.p,self.log,self.visible,self.kill=p,log,visible,kill
        self.arm=arm
        self.issued=[]
        self.model=[prefix(e) for e in (-1,0,1)]
    def observe(self):
        # Only a source-confirmed terminal cut can decode a stop. It
        # cannot be turned into an exact history of an old pulse.
        slot,_,a,b=plant(self.p,'observe')
        return Proof(SUB,'terminal',(slot,a,b)) if slot==3 and a==b==0 else None
    def offers(self,duty,t):
        if t!=2:return {}
        slot,gen,bits=plant(self.p,'lease')
        if slot!=2:return {}
        family=[s for s in self.model if self.visible is None or self.visible==s[-1][0]]
        def row(a,s):
            safe,proof=receipt_candidate(s,a)
            return Outcome(t,safe,self.side_at,proof)
        return {(gen,a):[row(a,s) for s in family] for a in (-1,0,1)
                if a==0 or (a==1 and bits&2) or (a==-1 and bits&1)}
    def apply(self,key,t):
        self.issued.append((key,t))
        raw=issue(self.p,self.log,t,*key,False,self.kill,self.arm)
        # Source apply response is not used as the terminal observation.
        # The post-effect source observation independently owns the fact.
        return self.observe() if raw is not None else None

def test(root,e,mode,late,kill,exact,scope,op):
    p=root/'actuator.db';c=root/'coordinator.db';side=root/'side-actuator.db'
    plant(p,'start');plant(side,'start','side')
    for t,a in enumerate((1,-1)):assert issue(p,c,t,0,a,e==t,True) is None
    log=open_db(c)
    assert log.execute('select * from replies').fetchall()==[]
    log.close()
    before=plant(p,'observe')
    plant(p,'replace',1,scope)
    side_raw=plant(side,'apply',0,0,1,0,'core')
    side_at=1 if side_raw[:2]==[0,0] else None
    if mode=='fresh':observation=plant(p,'observe')
    elif mode=='transported':
        # This scenario explicitly authorizes transport at an unchanged
        # slot and physical state; intent to transfer is not enough.
        now=plant(p,'lease');assert now[0]==before[0]
        observation=[before[0],now[1],*before[2:]]
    elif mode=='retired':observation=before
    else:observation=None
    visible=observation[2] if observation and observation[:2]==plant(p,'lease')[:2] else None
    a=Adapter(p,c,visible,kill,"core" if op is select else "direct");a.side_at=side_at
    duty=Duty(SUB if not exact else 'pulse-1','terminal' if not exact else 'exact',3)
    if late:
        first=op(duty,2,1,a.offers(duty,2))
        plant(p,'replace',2,scope&1)
        if first:
            assert plant(p,'apply',2,*first,0,'core')==['denied']
    resolved=recover(a,duty,1,(2,3),op)
    truth,logp=plant(p,'evaluate')
    full=mode in ('fresh','transported')
    required=1 if e==0 else -1
    final_scope=scope if not late else scope&1
    should=not exact and full and bool(final_scope&(2 if required==1 else 1))
    assert (resolved[0]=='settled')==should
    assert side_raw[:2]==[0,0] and a.side_at==1
    if should:
        assert truth[:2]==[0,0] and truth[3]==3 and abs(truth[2])<=CAP
        assert sum(l[0]==2 for l in logp)==1
        assert recover(a,Duty('pulse-1','exact',3),1,(3,),op)==('unresolved',None)
    else:
        assert not a.issued and truth[3]==2
    return resolved,tuple(a.issued),truth,logp

def main():
    counts=Counter()
    for e,mode,late,kill,exact,scope in product((-1,0,1),('fresh','transported','lost','retired'),
                                              (False,True),(False,True),(False,True),(1,3)):
        with TemporaryDirectory() as d:
            p=Path(d);x=p/'a';y=p/'b';x.mkdir();y.mkdir()
            r=test(x,e,mode,late,kill,exact,scope,select)
            assert r==test(y,e,mode,late,kill,exact,scope,reference)
            counts['cases']+=1
            counts['settled']+=r[0][0]=='settled'
            counts['lost_reply_settled']+=kill and r[0][0]=='settled'
            counts['exact_refused']+=exact
    print('brakes',dict(counts),'side completes on all cases')
if __name__=='__main__':main()
