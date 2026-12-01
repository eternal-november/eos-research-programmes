"""Wire-to-typed adapter for the two pinned simulator profiles."""
from contextlib import contextmanager
from pathlib import Path
from subprocess import Popen,PIPE
from fractions import Fraction as Q
import json,sys
ROOT=Path(__file__).resolve().parents[1]

def qualified(domain,values,decision):
    ready,raw=values
    if domain=='cave':
        # The installed cave scenario offers exactly one old terminal
        # slot, 1/8 tick before its deadline. A positive outcome never
        # licenses the alternate effect. Harness binds the transport.
        req=['terminal-absence','P',str(Q(decision)-Q(1,8))] if ready=='30' else None
    else:
        # This scenario already commissioned a read-only local request
        # before running. No claim of physical non-effect is decoded.
        req=['commissioned-read','station-role','0'] if ready=='30' else None
    request=(dict(kind=req[0],source=req[1],occurrence=1,delivered_at=req[2]) if req else None)
    held=None
    if raw is not None:
        s,n,at,end,word=raw
        r={'85':'A','86':'B'}.get(word)
        if r:held=dict(source=s,occurrence=n,route=r,delivered_at=at,valid_through=end)
    return dict(request=request,held=held)

@contextmanager
def installed(domain,folder,times):
    if domain not in ('cave','warehouse'):raise ValueError(domain)
    folder.mkdir(exist_ok=True)
    with Popen([sys.executable,'-I','-B',str(ROOT/'dispatcher.py'),domain,*map(str,times)],
               cwd=folder,text=True,stdin=PIPE,stdout=PIPE) as pipe:
        def exchange(*wire):
            print(json.dumps(wire),file=pipe.stdin,flush=True)
            a=pipe.stdout.readline()
            if not a:raise RuntimeError('canonical role stopped')
            return json.loads(a)
        def call(cmd,*args):
            if cmd=='stage':
                reply=exchange('install',*args)
                if reply.get('kind')!='installed':
                    raise RuntimeError('canonical role refused installation: '+reply.get('why','unknown'))
                return reply['place']
            if cmd=='observe':
                [obs]=args
                typed=qualified(domain,obs,times[0])
                a=exchange('record',dict(typed,transport_echo=obs))
                return a=={'kind':'recorded'}
            if cmd=='resume':
                a=exchange('resolve')
                return [a.get('route'),a['transport_echo']]
            raise ValueError(cmd)
        try:yield call
        finally:
            interrupted=sys.exc_info()[0] is not None
            pipe.stdin.close()
            code=pipe.wait(timeout=5)
            pipe.stdout.close()
            if code and not interrupted:raise RuntimeError('canonical role exit nonzero')
