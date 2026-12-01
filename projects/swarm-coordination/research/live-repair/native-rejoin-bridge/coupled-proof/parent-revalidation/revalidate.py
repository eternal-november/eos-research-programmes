"""Receiver-initiated splice of a real parent receipt into a retained scope."""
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

def played(policy,arm,cap,due,repair,n1,n2,ready,pm,slot,old_out,path,events,heads):
    wire='pull' if arm in ('qualified-pull','ordinary-pull') else arm
    with Popen([str(ROOT/'radio/revalidate'),str(cap),repair,n1,n2,pm,slot,wire,old_out,path],
               stdin=PIPE,stdout=PIPE,text=True) as p:
        def read():return p.stdout.readline().split()
        def send(z):print(z,file=p.stdin,flush=True)
        index=Index();seen=[events[2],events[1]]
        for e in seen:index.add(e)
        def decide(cut,raw,earned):
            proof=A.get(raw,raw)
            if cut==2 and old_out=='old-out' and cap==4:return '-'
            if earned and events[0] not in seen:
                seen.append(events[0]);index.add(events[0])
            if arm!='qualified-pull':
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
        requested=ask_tx=reply_tx=0
        if wire=='pull':
            out=int(read()[0])
            need=not stage and not parent2 and due==3 and ready<=3 and out+5<=cap and A.get(pick,pick) in GOOD
            send('?' if need else '-')
            parent2,requested,ask_tx,reply_tx=map(int,read())
            assert (not requested or ask_tx) and (not reply_tx or requested)
            if path=='request-lost':assert not requested
            if path=='reply-lost' and ask_tx:assert not parent2
        if wire=='hedge':parent2,reply_tx=map(int,read())
        send('-' if stage else decide(3,pick,parent2))
        done,h2,paid2=map(int,read())
        old,side,work,held,acquire,bank=map(int,read())
        assert (old,side,work,held)==(1,1,done,h1)
        assert (not h1 or not paid1) and (not h2 or not paid2)
        assert int(bool(work))==paid1+paid2
        if one in A:assert parent1 and bank
        if two in A:assert parent2 and bank
        p.stdin.close();assert p.wait(timeout=5)==0
        return work,h1,h2,parent1,parent2,int(tx1),int(tx2),paid1,paid2,acquire,bank,one,two,requested,ask_tx,reply_tx

def direct(cut,due,ready,names,cap):
    return reference(due,max(cut,ready),names,cap)

if __name__=='__main__':
    from collections import Counter
    counts=Counter()
    with TemporaryDirectory() as d:
        events,heads=produce(Path(d),False)
        for args in product((4,5),(2,3),
                      ('stable','before-first-view','after-first-view','rebind-and-return'),
                      ('current','lost','stale'),('current','lost'),(2,3,4),
                      ('earlier','later','lost'),('early-slot','late-slot'),
                      ('no-old-out','old-out'),('clear','request-lost','reply-lost')):
            args=(*args,events,heads)
            a=played(predecessor,'qualified-pull',*args)
            direct_a=played(direct,'ordinary-pull',*args)
            assert a==direct_a
            b=played(direct,'bundled',*args)
            c=played(direct,'split',*args)
            h=played(direct,'split-parent-first',*args)
            h2=played(direct,'hedge',*args)
            assert not a[0] or h2[0]==a[0]
            counts['hedge']+=bool(h2[0]);counts['hedge_responses_charged']+=h2[-1]
            counts['hedge_only_vs_pull']+=bool(h2[0] and not a[0])
            assert not b[0] or a[0]==b[0]  # preserving all successful bundled histories
            counts['cases']+=1
            counts['pull']+=bool(a[0])
            counts['bundled']+=bool(b[0])
            counts['split_any']+=bool(c[0] or h[0])
            counts['pull_only']+=bool(a[0] and not (b[0] or c[0] or h[0]))
            counts['split_only']+=bool(not a[0] and (c[0] or h[0]))
            counts['requests_charged']+=a[-2]
            counts['responses_charged']+=a[-1]
            counts['stale_fences']+=a[1]+a[2]
        # Branch has a real earlier valid scope but its late bundled refresh is erased.
        args=(5,3,'stable','current','lost',2,'later','early-slot','no-old-out','clear',events,heads)
        a=played(predecessor,'qualified-pull',*args)
        assert (a[0],a[-3:])==(3,(1,1,1))
        assert not played(direct,'bundled',*args)[0]
        # Same causal branch with a mandatory byte still charged locally.
        b=played(predecessor,'qualified-pull',*args[:8],'old-out',*args[9:])
        assert (b[0],b[-3:])==(0,(0,0,0))
        assert played(direct,'split',*args[:8],'old-out',*args[9:])[0]==3
        # A successful direct response cannot validate a no-longer-current scope.
        c=played(predecessor,'qualified-pull',*args[:2],'rebind-and-return',*args[3:])
        assert (c[0],c[2],c[-3:])==(0,1,(1,1,1))
        for path in ('reply-lost','request-lost'):
            p=played(predecessor,'qualified-pull',*args[:9],path,*args[10:])
            assert not p[0] and p[-2]==1
    for k,v in sorted(counts.items()):print(k,v)
    print('all complete matched adaptive traces agree; all previous and independent effects held')
    print('pull does not recover a stale scope or reserve sender capacity from earlier owed work')
