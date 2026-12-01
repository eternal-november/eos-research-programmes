"""Matched end-to-end operator with paid setup and stale scope refusal."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import contextmanager,ExitStack
from subprocess import Popen,PIPE
from itertools import product
import json,sys
import joined
import _enrolled_recheck as first
import select_at_effect as sweep
from permit_schedule import direct,published
from scope_port import V,E

HERE=Path(__file__).resolve().parent
@contextmanager
def session(root,role):
    root.mkdir(exist_ok=True)
    with Popen([sys.executable,'-I',str(HERE/'scope_port.py'),role],
            stdin=PIPE,stdout=PIPE,text=True,cwd=root) as p:
        def call(*row):
            print(json.dumps(row),file=p.stdin,flush=True)
            answer=p.stdout.readline()
            assert answer
            return json.loads(answer)
        def stop():
            p.terminate()
            assert p.wait(timeout=4)<0
        call.stop=stop
        try:yield call
        finally:
            p.stdin.close()
            assert p.wait(timeout=4) in (0,-15)
            p.stdout.close()

def ingress(s,d,msg):
    return [s,d,msg] if msg else None

def attempt(root,old,when,hold,alt,configuration,regime,kind):
    through=(kind=='native-rifl')
    with ExitStack() as stack:
        send=stack.enter_context(session(root/'issuer-db','issuer'))
        dest=stack.enter_context(session(root/'entry-db','entry'))
        def setup(r):
            nonlocal dest
            if regime=='setup-charged':
                assert first.radio_send(r,'0.125','P','J','44')=='44'
            if configuration=='enrolled':
                seed=send('offer')
                seen=first.radio_send(r,'0.5','P','J',seed,regime=='enroll-lost')
                ack=dest('enroll',ingress('P','J',seen))
                heard=first.radio_send(r,'0.625','J','P',ack,regime=='ack-lost')
                send('heard',ingress('J','P',heard))
                if regime=='restarted-entry':
                    assert heard
                    dest.stop()
                    dest=stack.enter_context(session(root/'entry-db','entry'))
        def stage(r,route,opened,_kind):
            if regime=='source-rebind':
                send('rebind')
            reserved=regime!='no-prior'
            if reserved:
                assert first.radio_send(r,'11.875','P','J','44')=='44'
            frame=send('issue',list(route('read')))
            assert (frame is None)==(not opened or regime=='source-rebind')
            actual=slot=None
            size=len(frame)//2 if frame else 0
            if frame:
                choices=('12.875',)
                slot=(published if through else direct)(choices,reserved,size)
                if slot:
                    actual=first.radio_send(r,slot,'P','J',frame,regime=='marker-lost')
            accepted=dest('receive',ingress('P','J',actual),slot)
            if regime=='local-revoke':dest('revoke')
            # An actual local transaction checks a separate current writer
            # authorization after permit delivery and before physical start.
            started=dest('start')
            if started!='started':
                assert first.radio_send(r,'13.125','B','Far','58')=='58'
                return size,accepted is not None,None
            oldwire=sweep.Radio
            try:
                sweep.Radio=lambda cap:joined.ScopedWindow(r,'13')
                arrival,path,activation=sweep.run(root/'crossing.sqlite',when,alt,hold,
                                                   'direct' if through else 'contingent')
            finally:sweep.Radio=oldwire
            return size,accepted is not None,arrival
        return first.trial(root,old,not old,'success','separate',kind,stage,setup)

def main():
    cases=[
        (o,w,h,True,c,r)
        for o,(w,h),c,r in product((False,True),(('inside',True),('before',True),('inside',False)),
                   ('enrolled','legacy'),('normal','no-prior'))
    ]
    cases+=[(True,'inside',True,True,'enrolled',r) for r in
                     ('setup-charged','enroll-lost','ack-lost','source-rebind','marker-lost','local-revoke','restarted-entry')]
    cases += [(True,'before',True,False,'enrolled','normal')]
    n=short=long=entry_held=index_calls=0
    for old,when,hold,alt,config,regime in cases:
        with TemporaryDirectory() as d:
            got=[]
            for k in ('checked','native-rifl'):
                root=Path(d)/k;root.mkdir()
                got.append(attempt(root,old,when,hold,alt,config,regime,k))
            index_calls+=sum(len(p.read_text().splitlines()) for p in (Path(d)/'native-rifl').rglob('native-index.calls'))
        assert got[0]==got[1],(when,hold,config,regime)
        t=got[0]
        assert t[0]==(True,True) and t[1]
        size,accepted,arrival=t[-1]
        want_success=(config=='enrolled' and regime in ('normal','restarted-entry') or regime=='no-prior') and alt
        assert (arrival is not None)==want_success,(when,hold,config,regime,t[-1])
        if regime=='local-revoke':assert accepted and arrival is None
        n+=1
        short+=arrival==3
        long+=arrival==31
        entry_held+=accepted and arrival is None
    assert (n,short,long,entry_held)==(32,7,12,2)
    assert index_calls>100
    print('32 paired joined episodes with paid enrollment; candidate and same-codec established assembly tie')
    print('19 delivered surveys (7 short, 12 detour); an earlier reserved byte blocks legacy but not a qualified short permit')
    print('unconfirmed enrollment, loss or source rebind cannot start a short permit; local revocation prevents physical start')
    print('no missing old disposition, ignored deadline, or extra successful route inferred from marker delivery alone')
if __name__=='__main__':main()
