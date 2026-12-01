"""Observe a whole episode under declared long contact impairment."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from contextlib import contextmanager,ExitStack
from fractions import Fraction as Q
from itertools import product
import sys,json
from _contact_base import joined,local,H
from shape_policy import NAME,durations

ROOT=Path(__file__).resolve().parent
PAYLOAD='53070c010201'

def physical_send(r,t,u,v,payload,outage):
    # Every challenged link uses the same declared interval law.
    # Actual delivery still comes from the pinned broker/rolling budgets.
    blocked=any((u,v)==(a,b) and Q(lo)<=Q(t)<Q(hi) for a,b,lo,hi in outage)
    return joined.first.radio_send(r,str(t),u,v,payload,blocked)

def permits(r,loss):
    # Independent permit retry schedule, neither attempt changes the old law.
    outage=(('P','J','12','56'),) if loss else ()
    xs=[physical_send(r,t,'P','J','56070c010201',outage) for t in ('12.875','14.125')]
    assert bool(xs[0])==bool(xs[1])==(not loss)
    return next((x for x in xs if x),None)

@contextmanager
def port(p,role):
    p.mkdir()
    with Popen([sys.executable,'-I',str(ROOT/'contact_roles.py'),role],
               stdin=PIPE,stdout=PIPE,cwd=p,text=True) as proc:
        def rpc(src,dst,raw):
            print(json.dumps([src,dst,raw] if raw else None),file=proc.stdin,flush=True)
            s=proc.stdout.readline()
            assert s
            return json.loads(s)
        try:yield rpc
        finally:
            proc.stdin.close();assert proc.wait(timeout=4)==0;proc.stdout.close()

def disposition(mode,may_forward):
    def report(r,cuts,at):
        begin=21+cuts
        # Era is absolute, not chosen after learning the first result.
        # A report may use the direct link or the paid two-hop local relay.
        outage=()
        if mode in ('direct-cut','direct-cut-tight'):outage=(('J','B','21','56'),)
        if mode=='late-direct-cut':outage=(('J','B','52','56'),)
        if mode=='both-cut':outage=(('J','B','21','56'),('J','A','21','56'))
        if mode=='outbound-cut':outage=(('A','B','21','56'),('J','B','21','56'))
        with ExitStack() as stack:
            B=stack.enter_context(port(at/'destination','surface'))
            A=stack.enter_context(port(at/'relay','carry'))
            # J does not observe B's result. If preauthorized to attempt two
            # paths, it does so on fixed slots regardless of direct delivery.
            direct=B('J','B',physical_send(r,begin,'J','B',PAYLOAD,outage))
            result=direct=='settled'
            relayed=None
            if may_forward:
                # Even a failed direct send consumes sender credit.
                hop='%.3f' % (begin+(1 if mode=='direct-cut-tight' else 1.125))
                relayed=A('J','A',physical_send(r,hop,'J','A',PAYLOAD,outage))
                if relayed:
                    d=physical_send(r,'%.3f' % (begin+2.125),'A','B',relayed,outage)
                    if not result and d:
                        outcome=B('A','B',d)
                        assert outcome=='settled'
                        result=True
                    elif d:assert B('A','B',d)=='same-exact-result'
        return ('delivered' if result else 'custodied' if relayed else 'outstanding')
    return report

def main():
    # Include healthy and separately failing report links with both permit
    # contact cases, and explicit absence of fallback/forwarding authority.
    n=done=custody=0
    for h,loss,mode,forward in product(H,(True,False),('normal','direct-cut','both-cut','outbound-cut','direct-cut-tight','late-direct-cut'),(True,False)):
        with TemporaryDirectory() as td:
            pair=[]
            for kind in ('checked','direct'):
                p=Path(td)/kind;p.mkdir()
                pair.append(joined.first.trial(p,True,False,'success','separate',kind,
                                  local(p,h,loss,True,permits,disposition(mode,forward))))
        assert pair[0]==pair[1]
        assert pair[0][0]==(True,True)
        expected='delivered' if mode=='normal' or mode=='direct-cut' and forward else (
                 'custodied' if mode=='outbound-cut' and forward else 'outstanding')
        motion=durations[h] if loss else 1
        expected=expected if motion is not None else None
        if mode=='late-direct-cut' and motion is not None:
            expected='delivered' if motion<31 or forward else 'outstanding'
        assert pair[0][-1]==(not loss,motion,expected),(h,loss,mode,forward,pair[0][-1],expected,pair[0][5][-6:])
        n+=1;done+=expected=='delivered';custody+=expected=='custodied'
    assert (n,done,custody)==({'tree':(24,5,1),'braid-kr':(72,27,6),'braid-rb':(72,29,6)}[NAME])
    print(NAME,n,done,custody,tuple(durations.values()),flush=True)



if __name__=='__main__':main()
