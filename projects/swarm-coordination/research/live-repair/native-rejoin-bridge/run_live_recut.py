"""A live finite predecessor bridge gets delivered local views, not native truth."""
from itertools import product
from tempfile import TemporaryDirectory
from replay import produce
from incremental import Index,whole
from pathlib import Path
from subprocess import Popen,PIPE
from finite_bridge import predecessor,reference
ROOT=Path(__file__).resolve().parent

def trial(policy,cap,due,repair,n1,n2,ready,pm,slot,events,heads,kind):
    with Popen([str(ROOT/'radio/live_recut'),str(cap),repair,n1,n2,pm,slot],
               text=True,stdin=PIPE,stdout=PIPE) as p:
        def read():return p.stdout.readline().split()
        index=Index()
        received=[events[2],events[1]]
        for evt in received:index.add(evt)
        def choose(cut,proof,parent):
            if parent and events[0] not in received:
                received.append(events[0]);index.add(events[0])
            if kind=='whole':
                installed,seen,_=whole(received)
                closed=all((k,v) in seen for k,v in heads.items())
            else:
                installed=index.forward
                closed=index.closed(heads,('A','B'))
            if not closed or proof not in ('J','F','R'):return '-'
            names=(installed['O'],'F' if proof=='R' else proof)
            selected=policy(cut,due,ready,names,cap)
            return proof if selected==cut else '-'
        one,tx1=read()
        parent1=int(read()[0])
        a=choose(2,one,parent1)
        print(a,file=p.stdin,flush=True)
        settled,held,paid1=map(int,read())
        two,tx2=read()
        parent2=int(read()[0])
        if two not in ('F','J','R') and not held:two_used=one
        else:two_used=two
        b='-' if settled else choose(3,two_used,parent2)
        print(b,file=p.stdin,flush=True)
        s2,h2,paid2=map(int,read())
        old,side,last,first_held=map(int,read())
        assert (old,side,last,first_held)==(1,1,s2,held)
        p.stdin.close()
        assert p.wait(timeout=5)==0
        assert not held or paid1==0
        assert int(bool(s2))==paid1+paid2  # every authorized job send is actually affordable
        assert not h2 or not paid2
        return one,a,settled,held,two,b,s2,old,side,tx1,tx2,paid1,paid2,parent1,parent2,h2

def direct(clock,due,ready,names,cap):
    return reference(due,max(clock,ready),names,cap)

def main():
    n=s=blocked=restored=returned=late_parent=0
    with TemporaryDirectory() as d:
        events,heads=produce(Path(d),False)
        cases=product((4,5),(2,3),('stable','before-first-view','after-first-view','rebind-and-return'),
            ('current','lost','stale'),('current','lost'),(2,3,4),('earlier','later','lost'),('early-slot','late-slot'))
        for cap,due,move,p,q,ready,pm,slot in cases:
            args=cap,due,move,p,q,ready,pm,slot,events,heads
            a=trial(predecessor,*args,'incremental')
            b=trial(direct,*args,'whole')
            c=trial(direct,*args,'incremental')
            assert a==b==c,(args,a,b,c)
            if a[3]:
                assert move in ('after-first-view','rebind-and-return') and a[1]=='F'
                if q=='current' and due==3:
                    assert a[6]==3
                    restored+=1
                    if move=='rebind-and-return':returned+=1
            if slot=='late-slot' and pm=='earlier' and (cap==4 or a[0]!='-'):assert not a[13] and not a[14]
            if pm=='lost':assert a[6]==0 and not a[13] and not a[14]
            if pm=='later':
                assert a[1]=='-'
                late_parent+=a[6]==3
            n+=1;s+=bool(a[6]);blocked+=a[3]+a[15]
    print(n,s,blocked,restored,returned,late_parent)
    print('later native binding can invalidate a previously truthful view after old work really settled')
    print('return to the same physical receiver does not renew the old generation')
    print('unchanged older measurement can occupy the earlier parent receive window on the native broker')
    print('current receiver scope and the actual causal parent must both be qualified')
    print('native outcomes agree with full-prefix rebuild and the factored cached control')
    print('only a current local receipt at the new cut can resume; earlier and independent work stay paid')
if __name__=='__main__':main()
