"""A public booking can partly identify the controlling law, but only under the live pairing."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
import json,sys
import run_maps
import live_relay as relay
import risk_charge as old
from risk_at_relay import formula,joined_event

A={'aligned':{'early':'E','busy':'L'},'swapped':{'early':'L','busy':'E'}}

def overlay():
    s=Path(__file__).with_name('risk_charge.py').read_text()
    def change(x,y):
        nonlocal s
        assert s.count(x)==1,x
        s=s.replace(x,y)
    change('    law,z,readiness,booking=case',"""    pairing,law,z,booking=case
    readiness='early' if A[pairing]['early']==law else 'late'""")
    change("{'E':'65','L':'6c'}[law],\n                 booking=='lost-law'",
           "{'aligned':'61','swapped':'73'}[pairing],\n                 booking=='lost-pair'")
    change("notation={None:None,'65':'E','6c':'L'}[target]",
           "notation={None:None,'61':'aligned','73':'swapped'}[target]")
    return s[s.index('def phase('):s.index('def main():')]

env=dict(vars(old));env['A']=A
exec(overlay(),env)
phase=env['phase']

def supported(tag,where):
    return {(l,s) for k,domain in A.items() for s,l in domain.items()
              if (tag is None or tag==k) and (where is None or where==s)}

def scoped(tag,where,base):
    # Read transport and risk from the very same authorized joint table.
    cases=supported(tag,where)
    for action,t in old.SLOTS.items():
        if all(formula(Q(action=='E'),l,'old')<=Q(1,2) and
               6+int(Q(0)<=t-old.ARRIVE[s]<=1)<=6 for l,s in cases):
            return action,old.stamp(base+t)
    return None,None

def control(tag,where,base):
    allowed={}
    for label,d in old.SLOTS.items():
        slot=old.stamp(base+d)
        for law,s in supported(tag,where):
            objective=sum(Q(joined_event(law,z,label),2) for z in (0,1))
            if objective>Q(1,2):break
            if old.native.published((slot,),((old.stamp(base+old.ARRIVE[s]),1),))!=slot:
                break
        else:allowed[slot]=label
    return (allowed[min(allowed,key=Q)],min(allowed,key=Q)) if allowed else (None,None)

def main():
    # The authoring choice does not change either individual support.
    assert all(set(s for _,s in supported(tag,None))=={'early','busy'} and
               set(l for l,_ in supported(tag,None))=={'E','L'} for tag in A)
    assert scoped('aligned','early',Q(26))[0]=='E'
    assert scoped('swapped','early',Q(26))[0]=='L'
    assert scoped('aligned','busy',Q(26))[0]=='L'
    assert scoped('swapped','busy',Q(26))[0] is None
    counts=Counter()
    with Popen([sys.executable,'-I',str(relay.ROOT/'cops_relay_actor.py')],
               stdin=PIPE,stdout=PIPE,text=True) as child:
        def cops(obs,roles,kind):
            print(json.dumps([obs,roles]),file=child.stdin,flush=True)
            return json.loads(child.stdout.readline())
        for a,l,z,b in product(A,('E','L'),(0,1),('live','lost-book','lost-pair')):
            case=a,l,z,b
            with TemporaryDirectory() as p:
                traces=[]
                for kind in ('checked','native-rifl'):
                    r=Path(p)/kind;r.mkdir()
                    run_maps.Popen=old.NATIVE_POPEN if kind=='checked' else old.compared_popen
                    try:
                        traces.append(relay.joined.first.trial(r,True,False,'success','separate',kind,
                                      phase(r,case,relay.decision if kind=='checked' else cops,
                                            scoped if kind=='checked' else control)))
                    finally:run_maps.Popen=old.NATIVE_POPEN
                logs=[q.read_text() for q in (Path(p)/'native-rifl').rglob('native-index.calls')]
                assert any('recover ok' in t for t in logs) and any('finish ok' in t for t in logs)
            assert traces[0]==traces[1] and traces[0][0]==(True,True)
            row=traces[0][-1]
            assert row[3]==(l if b=='live' and (a=='aligned' or l=='L') else None)
            counts['pairs']+=1;counts['admitted']+=row[3] is not None;counts['settled']+=row[5]
            print(json.dumps([case,row]),flush=True)
        child.stdin.close();assert child.wait(timeout=5)==0
    assert counts==Counter({'pairs':24,'admitted':6,'settled':3})
    print(json.dumps(dict(sorted(counts.items()))))
if __name__=='__main__':main()
