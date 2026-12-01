"""Real receipt, restart, rejoin, narrow operation and native publication."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sqlite3,sys

from carried_recurrence import Engine,BANK
from narrow_vault import initialize

HERE=Path(__file__).resolve().parent
JOB=3
USE=Q(41,8)
LATE=Q(21,4)
CAPS=('fresh','stale','missing','different-job','different-custody',
      'at-expiry','rebound-before-send')
PAYLOADS=('RA01','RB07')

def exercise(w,cut,lease,body,ref):
    with TemporaryDirectory(dir=w) as d:
        h=Path(d)
        e=Engine(8,'indexed',h/'J.sqlite')
        e.audit=False
        try:
            def revive():
                e.op(f'off {BANK}')
                e.op(f'on {BANK}')
                e.op(f'bind {BANK} Duty1')
                return e.scope()[1]
            def call(op,x):
                return run([sys.executable,'-B',str(HERE/'narrow_vault.py'),op,ref,str(h/'vault.sqlite')],
                    input=json.dumps(x),text=True,cwd=h,capture_output=True,timeout=8)
            # This is a native report, not a frame fabricated by the
            # recovering actor merely because a route reached Bank1.
            assert e.receive(.0625,'P','Duty1',body,BANK)==body
            old=e.receive(.125,BANK,'Archive',body,'J')
            assert old==body
            with e.db:e.db.execute('insert into pending values (?,?)',(JOB,old))
            observed=revive()
            assert e.receive(2.625,'P','Duty1','T001',BANK)=='T001'
            assert e.receive(3.6875,'P','Archive','SIDE','J')=='SIDE'
            received=e.receive(3.75,'J','Duty1',old,BANK)
            event=call('observe',[JOB,observed,received,cut])
            assert event.returncode==81 and not event.stdout
            current=revive()
            with sqlite3.connect(h/'vault.sqlite') as c:
                initialize(c)
                c.execute('insert into permits values (?,?,?,?,?)',
                          ('T001',JOB,observed,observed,str(LATE)))
                c.execute('insert into permits values (?,?,?,?,?)',
                          ('T002',JOB+(lease=='different-job'),
                           observed+int(lease=='different-custody'),current,
                           str(USE if lease=='at-expiry' else LATE)))
            grant=None
            if lease=='stale':
                grant='T001' # Real delivery before the old actor exited.
            elif lease!='missing':
                grant=e.receive(4.875,'P','Duty1','T002',BANK)
            req=[JOB,observed,current,grant,str(USE)]
            result=call('receipt-only',req)
            assert result.returncode==0,result.stderr
            token=json.loads(result.stdout)
            assert token in (None,'K003') and not any(v in result.stdout for v in PAYLOADS)
            if lease=='rebound-before-send':
                revive()
            # The effect qualification is distinct from the read. A live
            # result from the reader cannot itself authorize publication
            # through a different allocation incarnation.
            sent=(token is not None and e.scope()[1]==current)
            if sent:
                assert e.receive(float(USE),BANK,'Archive',token,'J')==token
                with e.db:e.db.execute('delete from pending where job=?',(JOB,))
            assert e.receive(6.75,'Q','Independent','D','Far')=='D'
            pending=e.db.execute('select raw from pending').fetchall()
            assert pending==([] if sent else [(body,)])
            exercised=(h/'native-index.calls').is_file()
            assert exercised==(ref=='native-rifl' and token is not None)
            # The initial receipt bodies and source audit stay in trusted
            # roles; only the successor's API input/output is compared
            # for payload non-disclosure.
            view=(tuple(req),token,sent)
            return view,tuple(e.history)
        finally:e.close()

def main():
    with TemporaryDirectory() as d:
        for cut,lease in product(('before','after'),CAPS):
            scopes=[]
            for body in PAYLOADS:
                a,b=[exercise(d,cut,lease,body,m) for m in ('direct','native-rifl')]
                assert a==b
                assert a[0][2]==(cut=='after' and lease=='fresh')
                assert bool(a[0][1])==(cut=='after' and lease in ('fresh','rebound-before-send'))
                scopes.append(a[0])
            assert scopes[0]==scopes[1]
            print(json.dumps([cut,lease,scopes[0][1],scopes[0][2]],ensure_ascii=True))
if __name__=='__main__':main()
