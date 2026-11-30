"""Carryover-neutral experiment is an intervention, not two delivered reports."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
from radio_io import Radio

X=tuple(product((0,1),repeat=2))

def run(old,new,first,plan,redraw=False,late=False):
    # The simulator alone gets the two fixture settings; downstream code
    # sees only native receipts. Five enumerated preparations are compared.
    p=subprocess.Popen([str(HERE/'gate'),*map(str,old+new)],stdin=subprocess.PIPE,
                       stdout=subprocess.PIPE,text=True)
    net=Radio(5 if plan=='capfive' else 4);answer=[None,None];reset=False
    def plant(s):
        print(s,file=p.stdin,flush=True)
        r=p.stdout.readline().strip()
        assert r
        return r
    def probe(k,i,t,reply):
        assert net.send(t,'A' if k==0 else 'B','C',bytes([i]))[:3]==(1,1,bytes([i]))
        v=int(plant("p "+str(i)))
        r=net.send(reply,'J','Far',bytes([v]))
        assert r[:3]==(1,1,bytes([v]))
        answer[k]=r[2][0]
    try:
        assert net.send('.01','P','C',b'KK')[:3]==(1,1,b'KK')
        probe(0,first,'.10','.20')
        if plan=='inline':
            # If done immediately, it fits but displaces the second probe.
            # The only authorized action sequence leaves the old and
            # second obligations first. Do not spend from their port.
            assert answer[0] in (0,1)
        elif plan in ('separate','capfive'):
            if late:
                # It is not lawful to rewind after the second action.
                assert answer[0] in (0,1)
            else:
                sig=net.send('.25','Side','Private' if plan=='separate' else 'C',b'R')
                assert sig[:3]==(1,1,b'R')
                assert plant('s' if redraw else 'r')=='reset'
                reset=True
        elif plan=='overcommit':
            assert net.send('.25','Side','C',b'R')[:3]==(1,1,b'R')
            assert plant('r')=='reset'
            reset=True
            fail=net.send('.35','B','C',bytes([1-first]))
            assert fail[:3]==(1,0,None)
        else: assert plan=='serial'
        if plan!='overcommit':probe(1,1-first,'.35','.45')
        if late and plan=='separate':
            late_receipt=net.send('.55','Side','Private',b'R')
            assert late_receipt[:3]==(1,1,b'R') and plant('s' if redraw else 'r')=='reset'
        assert net.send('.90','Side','B',b'GG')[:3]==(1,1,b'GG')
        return tuple(answer),reset,tuple(net.tape)
    finally:
        p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close();net.close()

def pure(old,new,first,plan,redraw,late):
    return (old[first], None if plan=='overcommit' else
            (new if redraw else old)[1-first] if plan in ('separate','capfive') and not late else 0)

def pop(q):
    return {x:(q if x[0]==x[1] else 1-q)/2 for x in X}

def counts(cache,q,first,plan,lam):
    t=Counter()
    for a,b in product(X,repeat=2):
        held=lam(a) if callable(lam) else lam
        for pers,w in ((True,held),(False,1-held)):
            if not w:continue
            # The independent replacement pattern is fair even conditional
            # on the earlier one. At this phase only its opposite lane is used.
            out=cache[a,b,first,plan,not pers,False]
            t[out]+=pop(q)[a]*F(1,4)*w
    return dict(t)

def main():
    cache={};traces={};n=0
    for old,new,first,plan,redraw in product(X,X,range(2),('serial','inline','separate','overcommit','capfive'),(False,True)):
        result,res,tape=run(old,new,first,plan,redraw)
        assert result==pure(old,new,first,plan,redraw,False)
        if plan=='separate':assert res
        tag=(first,plan,result)
        if tag in traces:assert tape==traces[tag]
        traces[tag]=tape
        cache[old,new,first,plan,redraw,False]=result;n+=1
    for a,i in product(X,range(2)):
        assert run(a,a,i,'separate',False,True)[0]==(a[i],0)
        n+=1
    low,high=F(3,10),F(2,5);threshold=F(3,8)
    for i in range(2):
        assert counts(cache,low,i,'serial',1)==counts(cache,high,i,'serial',1)
        assert counts(cache,low,i,'inline',1)==counts(cache,high,i,'inline',1)
        assert counts(cache,low,i,'separate',1)!=counts(cache,high,i,'separate',1)
        assert counts(cache,low,i,'capfive',1)==counts(cache,low,i,'separate',1)
        assert counts(cache,low,i,'separate',F(1,2))==counts(cache,high,i,'separate',1)
        d=counts(cache,low,i,'separate',F(1,2))
        assert d[(1,1)]==F(1,5)
    assert low<threshold<high
    assert (low/2,high/2)==(F(3,20),F(1,5))
    # Composition control: an unconditional persistence frequency does
    # not make persistence independent of the old pair. Both endpoints
    # below have retention 1/2 and the *same full observed pair*.
    lo2,hi2=F(3,20),F(13,20)
    def persistence(q):
        a=F(3,20)
        return lambda x:a/q if x[0]==x[1] else (F(1,2)-a)/(1-q)
    for first in range(2):
        goal=counts(cache,high,first,'separate',1)
        for q in (lo2,hi2):
            held=persistence(q)
            assert sum(pop(q)[x]*held(x) for x in X)==F(1,2)
            assert counts(cache,q,first,'separate',held)==goal
    # Whole range follows a+qcomp=that cohort's mass; finite exact grid
    # verifies extreme feasibility and the scalar algebra in calibrated bins.
    for l in range(20,41):
        lam=F(l,40);a=F(2,5)-(1-lam)/2
        for j in range(1,40):
            qq=F(j,40)
            lo=max(0,qq+lam-1);hi=min(qq,lam)
            algebra=(lo<=a<=hi)
            candidate=[a/qq,(lam-a)/(1-qq)]
            assert algebra==all(0<=p<=1 for p in candidate)
            if algebra:
                assert lo2<=qq<=hi2
                assert counts(cache,qq,0,'separate',lambda x:candidate[int(x[0]!=x[1])])==counts(cache,high,0,'separate',1)
    def minimax(lower,upper,cost):
        u,v=cost-lower,upper-cost
        return v/(u+v),u*v/(u+v)
    assert minimax(F(3,20),F(1,5),F(3,16))==(F(1,4),F(3,320))
    assert minimax(lo2/2,hi2/2,F(3,16))==(F(11,20),F(99,1600))
    print('state-dependent persistence widens the agreement interval to [3/20,13/20] at the same observed pair law')
    print(n,'native physical and broker runs match the response law')
    print('serial and late reset never identify the unconditioned pair')
    print('observed agreement 2/5 gives unconditioned agreement in [3/10,2/5] under qualified persistence in [1/2,1]')
    print('unconditioned both-fail risk spans [3/20,1/5], crossing preparation cost 3/16')
if __name__=='__main__':main()
