"""One online broker state projected into the unchanged primitive selector."""
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import contextmanager
from collections import Counter
from itertools import product

from native import initial,first_rebind,view,transitions
from search import make,direct
from invoke import invoke,normalize

@contextmanager
def wire():
    p=subprocess.Popen([str(Path(__file__).resolve().with_name('wire'))],
        text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    def dispatch(t,available,src,dst,body):
        p.stdin.write(f'{t} {int(available)} 0 {src} {dst} {body}\n')
        p.stdin.flush()
        raw=p.stdout.readline().strip()
        assert raw
        if raw=='-':return None
        a,b,c=raw.split(':')
        assert (a,b,c)==(src,dst,body)
        return a,b,c
    try:yield dispatch
    finally:
        p.stdin.close()
        assert p.wait(timeout=10)==0
        p.stdout.close()

def telemetry(db):
    exe=Path(__file__).resolve().with_name("air_worker.py")
    return normalize(json.loads(subprocess.check_output(
        ["python3","-B",str(exe),str(db)],text=True)))

def accepted(event):
    if event is None:return None
    src,dst,body=event
    if dst!='Base' or src not in ('P','Q') or len(body)!=2 or body[0]!='2':return None
    return {'N':'north','S':'south'}.get(body[1])

def source_token(db):
    # This observer executes on the plant side. It is not an API
    # accessible to the receiving planner; forwarding uses Q's callback.
    phase,_,_,blocked,*_=invoke(db,'view','timely')
    assert phase==2
    return '2'+{'north':'N','south':'S'}[blocked]

def cell(raw,seen,mode):
    return frozenset(s for s in raw if view(s,mode)==tuple(seen))

def one(db,side,pdirect,copy_link,relay_link,use_copy,algorithm):
    assert invoke(db,'init')=='ready'
    assert invoke(db,'first')=='applied'
    assert invoke(db,'issue',1,'enter',1)=='applied'
    base=frozenset({first_rebind(initial())})
    raw={s2 for s in base for s2 in transitions(s,'enter','normal')}
    with wire() as dispatch:
        old=dispatch(0,True,'P','Base','1N')
        assert old is not None and accepted(old) is None
        assert invoke(db,'fault',side)=='applied'
        body=source_token(db)
        primary=dispatch(1,pdirect,'P','Base',body)
        assert bool(primary)==pdirect
        receipts=[old,primary]
        if use_copy:
            copy=dispatch(2,copy_link,'P','Q',body)
            assert bool(copy)==copy_link
            if copy is not None:
                assert copy[:2]==('P','Q')
                forwarded=dispatch(3,relay_link,'Q','Base',copy[2])
                assert bool(forwarded)==relay_link
                receipts.append(forwarded)
        delivered={c for r in receipts if (c:=accepted(r))}
        assert len(delivered)<=1
        cue=next(iter(delivered),'')
        mode='timely' if cue else 'late'
        # Local telemetry at this cut deliberately withholds the exit
        # indication. Only a valid Base callback can fill that field.
        own=list(telemetry(db))
        assert own[0]==2 and own[3]==''
        own[3]=cue
        b=cell(raw,own,mode)
        assert len(b)==(1 if cue else 2)
        request=make(mode,'normal') if algorithm=='common' else lambda s:direct(s,'normal',mode)
        trace=[]
        if not cue:
            assert not request(b)
            assert invoke(db,'issue',2,'wait',2)=='applied'
            for t in (3,4,5):
                assert invoke(db,'issue',t,'wait',2)=='applied'
        else:
            for t in (2,3,4,5):
                a=request(b)[0];trace.append(a)
                if t==4:assert invoke(db,'issue',4,a,1)=='denied'
                assert invoke(db,'issue',t,a,2)=='applied'
                outcome=telemetry(db)
                # Carry the qualified source indication learned earlier;
                # no late direct read of the blocked exit.
                out=list(outcome);out[3]=cue
                b=cell({u for s in b for u in transitions(s,a,'normal')},out,mode)
                assert len(b)==1
        result,log,ledger=invoke(db,'truth')
        assert result['phase']==6
        paid={v[0]:v[1] for v in ledger}
        assert paid==({'D':2,'S':3,'O':5} if cue else {'D':2})
        if cue:
            actual=next(v for v in ledger if v[0]=='O')
            assert json.loads(actual[2])==[1 if side=='north' else 2,2,2]
        # Same two duties still pending at the later fault after an actual
        # entry, before any network availability is consumed by the planner.
        record=next(v for v in log if v[1].startswith('fault:'))
        retained=json.loads(record[2])
        assert retained['work']==0 and retained['image'][1][0][:2]==[2,2]
        return tuple(trace),paid

def main():
    totals=Counter()
    with TemporaryDirectory() as tmp:
        for side,p,c,r,copy in product(('north','south'),*( (False,True),)*4):
            folder=Path(tmp)
            n=totals['profiles']
            a=one(folder/f'{n}-c',side,p,c,r,copy,'common')
            d=one(folder/f'{n}-d',side,p,c,r,copy,'direct')
            assert a==d
            assert ('O' in a[1])==(p or (copy and c and r))
            totals['profiles']+=1
            totals['joint']+=('O' in a[1])
            totals['side']+=('D' in a[1])
            totals['joint despite primary failure']+=(not p and 'O'in a[1])
    print(json.dumps(totals,sort_keys=True))

if __name__=='__main__':main()
