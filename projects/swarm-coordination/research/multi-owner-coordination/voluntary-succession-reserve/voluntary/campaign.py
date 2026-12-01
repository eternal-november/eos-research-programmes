"""Paired native world effects and delivered economic-scope decisions."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing,contextmanager,ExitStack
from subprocess import Popen,PIPE
from itertools import product
import json,sys,os
BASE=Path(sys.argv[1]).resolve(); HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE/'held/input'))
from radio_io import Radio
from protocol import quote,pack,OLD

@contextmanager
def port(root,script,*args):
    root.mkdir(exist_ok=True)
    p=Popen([sys.executable,'-I',str(HERE/script),*map(str,args)],cwd=root,
            stdin=PIPE,stdout=PIPE,text=True)
    planned=False
    try:
        def cmd(*data):
            nonlocal planned
            print(json.dumps(data),file=p.stdin,flush=True)
            text=p.stdout.readline()
            if data[0]=='choose-crash':
                planned=True
                assert not text and p.wait(timeout=5)==61
                return None
            return json.loads(text)
        yield cmd
    finally:
        p.stdin.close();assert p.wait(timeout=5)==(61 if planned else 0);p.stdout.close()

def send(r,t,src,dst,raw,lost=False):
    if not raw:return None
    z=r.send(t,src,dst,bytes.fromhex(raw),lost)
    return z[2].hex() if z[2] is not None else None

def run(d,arm,cost,cap,prior,mode,explicit=None):
    with ExitStack() as s:
        d.mkdir()
        fence=s.enter_context(port(d/'old','holder.py',BASE,'old',cost))
        entrant=s.enter_context(port(d/'new','holder.py',BASE,'new',3))
        independent=s.enter_context(port(d/'independent','holder.py',BASE,'diagnostic',0))
        finances=s.enter_context(port(d/'ledger','fund.py',arm,cap,cost,3))
        wire=s.enter_context(closing(Radio(6)))
        diag=independent('earlier-effect')
        assert diag and send(wire,'5.5','Side','Far',diag)==diag
        earlier=fence('earlier-effect') if prior else None
        offer=finances('offer') if explicit is None else finances('offer',explicit)
        delivered=send(wire,'6.25','J','C',offer,mode=='offer-lost')
        # An already owed output shares the receiver with eventual proof.
        if mode in ('charged','retimed'):
            assert send(wire,'6.625','P','J','44')=='44'
        if mode in ('writer-exit','exit-and-erasure'):
            assert fence('choose-crash','J','C',delivered) is None
            fence=s.enter_context(port(d/'old','holder.py',BASE,'old',cost))
            old_choice,proof=fence('choose','J','C',None)
        else:
            old_choice,proof=fence('choose','J','C',delivered)
        raw=send(wire,'7.75' if mode=='retimed' else '7.625','C','J',proof,mode in ('return-lost','exit-and-erasure'))
        if old_choice=='retired':
            assert fence('earlier-effect') is None
        elif prior:
            assert proof==earlier
        retired=finances('observe-old','C','J',raw)
        grant=finances('entrant-offer')
        second=send(wire,'9','J','B',grant,mode=='entrant-grant-lost')
        work=entrant('entrant-effect','J','B',second)
        later=send(wire,'10.125','B','J',work,mode=='entrant-proof-lost')
        acknowledged=finances('observe-entrant','B','J',later)
        exact_old,exact_new=fence('audit'),entrant('audit')
        state=finances('audit')
        assert len(exact_old[1])==int(old_choice=='performed')
        assert len(exact_new[1])==int(work is not None) and len(independent('audit')[1])==1
        assert (old_choice=='retired')==bool(exact_old[2])
        assert bool(grant)==(retired=='retirement-due')
        assert not grant or old_choice=='retired'
        return dict(tender=offer,source_choice=old_choice,old_received=retired,entrant=bool(work),
                    entrant_received=acknowledged,backed=state[0],rows=state[1]),wire.tape,exact_old,exact_new

def pair(c):
    with TemporaryDirectory() as p:
        out=[run(Path(p)/arm,arm,*c) for arm in ('compiled','direct')]
    assert out[0]==out[1]
    return dict(case=c,**out[0][0])

def main():
    cases=list(product((3,0),(4,5,6,8,9),(False,True),
         ('normal','offer-lost','charged','retimed','return-lost','entrant-grant-lost','entrant-proof-lost','writer-exit','exit-and-erasure')))
    if int(os.getenv('SUCC_JOBS','1'))>1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(int(os.environ['SUCC_JOBS'])) as ex:
            for x in ex.map(pair,cases):print(json.dumps(x),flush=True)
    else:
        for c in cases:print(json.dumps(pair(c)),flush=True)
    # At exact economic indifference the older source retains its old right;
    # ample bookkeeping credit cannot manufacture strict willingness.
    for old,b in ((3,1),(0,4)):
        with TemporaryDirectory() as p:
            d,_,o,_=run(Path(p)/'model','compiled',old,9,False,'normal',b)
        assert d['tender']==quote(b) and d['source_choice']=='performed' and not d['entrant']
        assert len(o[1])==1
        print(json.dumps(dict(control='exact-indifference',cost=old,amount=b,source=d['source_choice'])))
if __name__=='__main__':main()
