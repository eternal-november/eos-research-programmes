"""Current scope + independently collected parent in one finite source codeword."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from itertools import product
from replay import produce
from incremental import Index,whole
from finite_bridge import predecessor,reference
ROOT=Path(__file__).resolve().parent
A={'a':'F','b':'J','c':'R'}
GOOD=('F','J','R')

def played(policy,arm,cap,due,repair,n1,n2,ready,pm,slot,events,heads):
    wire='bundled' if arm!='split' and arm!='split-parent-first' else arm
    with Popen([str(ROOT/'radio/coupled'),str(cap),repair,n1,n2,pm,slot,wire],
               stdin=PIPE,stdout=PIPE,text=True) as p:
        def read():return p.stdout.readline().split()
        def send(z):print(z,file=p.stdin,flush=True)
        index=Index();seen=[events[2],events[1]]
        for e in seen:index.add(e)
        def decide(cut,raw,earned):
            proof=A.get(raw,raw)
            if earned and events[0] not in seen:
                seen.append(events[0]);index.add(events[0])
            if arm=='ordinary-packing':
                now,closed,_=whole(seen)
                valid=all((k,v) in closed for k,v in heads.items())
            else:
                now=index.forward
                valid=index.closed(heads,('A','B'))
            if proof not in GOOD or not valid:return '-'
            pair=(now['O'],'F' if proof=='R' else proof)
            return proof if policy(cut,due,ready,pair,cap)==cut else '-'
        one,tx1=read()
        parent1=int(read()[0]);send(decide(2,one,parent1))
        stage,h1,paid1=map(int,read())
        two,tx2=read()
        parent2=int(read()[0])
        pick=two if two in GOOD or two in A or h1 else one
        send('-' if stage else decide(3,pick,parent2))
        done,h2,paid2=map(int,read())
        old,side,work,held,acquire,bank=map(int,read())
        assert (old,side,work,held)==(1,1,done,h1)
        assert (not h1 or not paid1) and (not h2 or not paid2)
        assert int(bool(work))==paid1+paid2
        if one in A:assert parent1 and bank
        if two in A:assert parent2 and bank
        p.stdin.close();assert p.wait(timeout=5)==0
        return work,h1,h2,parent1,parent2,int(tx1),int(tx2),paid1,paid2,acquire,bank,one,two

def direct(cut,due,ready,names,cap):
    return reference(due,max(cut,ready),names,cap)

if __name__=='__main__':
    n=both=separate=better=split_only=held=lost=0
    with TemporaryDirectory() as d:
        events,heads=produce(Path(d),False)
        for cap,due,move,p,q,ready,pa,slot in product((4,5),(2,3),
                      ('stable','before-first-view','after-first-view','rebind-and-return'),
                      ('current','lost','stale'),('current','lost'),(2,3,4),
                      ('earlier','later','lost'),('early-slot','late-slot')):
            args=cap,due,move,p,q,ready,pa,slot,events,heads
            a=played(predecessor,'qualified',*args)
            b=played(direct,'ordinary-packing',*args)
            c=played(direct,'split',*args)
            h=played(direct,'split-parent-first',*args)
            assert a==b
            assert not (pa=='lost' and (a[0] or a[10]))
            if pa=='lost':lost+=1
            n+=1;both+=bool(a[0]);separate+=bool(c[0] or h[0])
            better+=bool(a[0] and not (c[0] or h[0]));held+=a[1]+a[2]
            split_only+=bool(not a[0] and (c[0] or h[0]))
        w=(5,2,'stable','current','current',2,'earlier','late-slot',events,heads)
        a=played(predecessor,'qualified',*w)
        c=played(direct,'split',*w)
        h=played(direct,'split-parent-first',*w)
        assert (a[0],c[0],h[0])==(2,0,0) and a[9:12]==(1,1,'a')
        # When the combined refresh is lost, an earlier valid F can
        # still compose with a separately delivered late parent.
        w=(4,3,'stable','current','lost',2,'later','early-slot',events,heads)
        a=played(predecessor,'qualified',*w)
        b=played(direct,'split',*w)
        assert (a[0],b[0])==(0,3) and a[10]==1 and b[4]==1
    print(n,both,separate,better,split_only,held,lost)
    print('one last receive byte suffices only after the publisher actually acquires the old parent')
    print('both acquisition charges and transported scope are real; ordinary matched packing ties')
    print('combined earlier evidence cannot authorize a changed generation at the effect port')
