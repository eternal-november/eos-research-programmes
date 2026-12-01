"""Decide the civil fixture's assurance predicate on a joint source tape."""
from itertools import product
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from copy import deepcopy
from local_rays import A,Z,R,base,block,walls,SCENES,look,route
import _tapped as tapped
import select_at_effect as base_run

FAST=(A,Z)
LONG=route((0,2))
def check(rows):
    c=tuple(rows[0])
    assert c[0]=='contract' and c[1] in (0,1) and c[3]==31
    delay,alternate,deadline=c[1:]
    assert type(alternate) is bool
    ready=None
    clock=0
    inbox=None
    ray=None
    reads={}
    offered=False
    choice=False
    requested=None
    activated=False
    route_taken=None
    next_edge=0
    active=1
    held=False
    cleared=False
    diagnostic=False
    outcome=None
    for event,*args in rows[1:]:
        if event=='delivery':
            sender,receiver,receipt,t=args
            if (sender,receiver)==('P','J'):
                assert inbox is None and not choice and (receipt,t)==('52','1.25')
                inbox=receipt
            elif (sender,receiver)==('Side','Far'):
                assert not diagnostic and (receipt,t)==('44','4.5')
                diagnostic=True
            else:
                assert (sender,receiver)==('J','B') and receipt=='53'
                assert route_taken and outcome is None and next_edge==len(route_taken)-1
                if route_taken==FAST:assert cleared
                outcome=2+next_edge
                assert Fraction(t)==8+outcome and outcome<=deadline
        elif event=='ray':
            cut,d,value=args
            assert ready==('read',d) and not offered and d in (-1,1) and d not in reads
            assert cut==len(reads) and ray is None and value==look(0,d)
            ray=(d,value)
            clock=cut+1
        elif event=='actor':
            call,answer=args
            if call[0]=='start':
                assert ready is None and not reads and tuple(call)==('start',inbox,31,'sense') and inbox is not None
            else:
                assert ray and not offered and tuple(call)==('measured',*ray)
                reads[ray[0]]=ray[1]
                ray=None
            if len(reads)==2:
                assert answer==['move',[list(A),list(Z)],1]
                offered=True
                ready=None
            else:
                assert answer[0]=='read' and answer[1] in (-1,1) and answer[1] not in reads
                assert len(answer)==3 and answer[2]==1
                ready=tuple(answer[:2])
        elif event=='choice':
            t,epoch,armed,path=args
            assert offered and not choice and t==clock==2 and epoch==active
            choice=True
            route_taken=tuple(map(tuple,path)) if path else None
            allowed=FAST if epoch==1 and delay else LONG if alternate else None
            assert route_taken==allowed and bool(armed)==(route_taken==FAST)
            held=bool(armed)
        elif event=='request':
            t,=args
            assert offered and requested is None and t in (2,3)
            assert t>=clock
            clock=t
            requested=t
        elif event=='activation':
            t,epoch=args
            assert requested is not None and not activated and not held and active==1 and epoch==2
            assert requested<=t<=requested+delay
            assert t>=clock
            clock=t
            activated=True
            active=epoch
        elif event=='swept':
            t,epoch,u,v=args
            u,v=tuple(u),tuple(v)
            assert choice and route_taken is not None and epoch==active
            assert next_edge+1<len(route_taken) and t==3+next_edge
            assert (u,v)==tuple(route_taken[next_edge:next_edge+2])
            assert v in base[u] and not block(u,v,walls+SCENES[2 if active==2 else 0],R)
            if route_taken==FAST:assert held and active==1
            if requested is not None and not activated:
                assert held and t<=requested+delay
            assert t>=clock
            clock=t
            next_edge+=1
        elif event=='clearance':
            t,=args
            assert held and not cleared and route_taken==FAST and next_edge==1 and t==clock==3
            cleared=True
            held=False
        else:
            raise AssertionError(event)
    assert diagnostic and offered and choice and ray is None and not held
    assert (requested is not None)==activated
    assert (outcome is not None)==(route_taken is not None)
    return outcome

def outcome_only(rows):
    """Tempting report dashboard: no indication of discarded evidence."""
    visible=[tuple(x) for x in rows if x[:1]==['delivery'] and x[1:3]!=['P','J']]
    return tuple(visible)

def locate(rows,typ):
    return next(i for i,x in enumerate(rows) if x[0]==typ)

def perturb(rows):
    a=deepcopy(rows)
    # Correct timestamp, wrong causal order: activate at the same cut
    # before the footprint has cleared.
    j=locate(a,'activation')
    item=a.pop(j)
    a.insert(locate(a,'swept'),item)
    yield 'activation before clearance',a
    a=deepcopy(rows);a[0][1]=0
    yield 'different prior maximum delay',a
    a=deepcopy(rows)
    j=locate(a,'choice')
    a.insert(j,['actor',['current_epoch',1],['move',[list(A),list(Z)],1]])
    yield 'undeclared privileged input',a
    a=deepcopy(rows);a.pop(locate(a,'swept'))
    yield 'report with no swept edge',a
    a=deepcopy(rows);a.pop(locate(a,'request'))
    yield 'activation with no actual request',a
    a=deepcopy(rows)
    # Same result report but no actual local right for the footprint.
    a[locate(a,'choice')][3]=0
    yield 'clearance with no live hold',a

def main():
    count=0; mutated=0
    for w,b,h in product(('never','before','inside','after'),(False,True),(False,True)):
        for mode in ('contingent','direct'):
            with TemporaryDirectory() as p:
                rows=[]
                def log(*args):
                    import json
                    rows.append(json.loads(json.dumps(args)))
                q=Path(p)
                x=base_run.run(q/'pristine.sqlite',w,b,h,mode)
                y=tapped.run(q/'tapped.sqlite',w,b,h,mode,log)
                assert x==y
                assert check(rows)==y[0]
                count+=1
                if w=='inside' and b and h:
                    for name,bad in perturb(rows):
                        assert outcome_only(rows)==outcome_only(bad),name
                        try:check(bad)
                        except AssertionError:mutated+=1
                        else:raise AssertionError(('undetected tape',name))
    assert count==32 and mutated==12
    print('32 exact native pairs: audit-only taps preserve the original effect and receipt results')
    print('12 equal-outcome audit mutants rejected: source order, prior duty, actual input, effect, request and live hold')
if __name__=='__main__':main()
