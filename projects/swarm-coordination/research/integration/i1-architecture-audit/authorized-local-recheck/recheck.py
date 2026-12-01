"""Actual charged local recheck after reply erasure and a primary exit."""
from subprocess import Popen,PIPE
from pathlib import Path
from contextlib import ExitStack
from tempfile import TemporaryDirectory
from itertools import product
import json,sys
from islands import Island,pair_gate
from replay import Radio,radio_send,ROOT

HERE=Path(__file__).resolve().parent
MODES=('success','query-lost','reply-lost','inclusive','revoked','stale-key')
class LocalProcess:
    def __init__(self,folder,role,source,kind):
        folder.mkdir()
        self.p=Popen([sys.executable,'-I',str(HERE/'recheck_actor.py'),role,str(source),kind],
                     cwd=folder,stdin=PIPE,stdout=PIPE,text=True)
    def __enter__(self):return self
    def __exit__(self,*exc):
        self.p.stdin.close()
        assert self.p.wait(timeout=4)==0
        self.p.stdout.close()
    def __call__(self,*args):
        print(json.dumps(args),file=self.p.stdin,flush=True)
        return json.loads(self.p.stdout.readline())

def trial(root,prior,right_prior,mode,cross,kind):
    r=Radio(6)
    v=Popen([str(ROOT/'vda/accepted_extension'),'serve'],stdin=PIPE,stdout=PIPE,text=True)
    def route(x):
        print(x,file=v.stdin,flush=True)
        return tuple(map(int,v.stdout.readline().split()))
    try:
        with ExitStack() as S:
            left=Island(root/'left',7,('C','J','P'),kind,S)
            right=Island(root/'right',9,('B','A','Side'),kind,S)
            follower=S.enter_context(LocalProcess(root/'querying','new',7,kind))
            witness=S.enter_context(LocalProcess(root/'witness','witness',7,kind))
            gate=S.enter_context(pair_gate(root))
            assert route('grant')==(1,3,3)
            assert r.send('3.875','C','P',b'L')[2]==b'L'
            assert r.send('4','B','Side',b'R')[2]==b'R'
            left.boot_failure(prior);right.boot_failure(right_prior)
            left.local_status(r,'5.125',True);right.local_status(r,'5.25',False)
            if mode=='inclusive':
                right.local_grant(r,'6.5')
                left.local_grant(r,'6.625')
            else:
                left.local_grant(r,'6.375')
                right.local_grant(r,'6.5')
            op,msg=follower('initial',left.seen,left.grant)
            assert op=='qualified-read'
            q=radio_send(r,'6.875','J','C',msg,mode=='query-lost')
            # The actual local witness only responds to an earned request;
            # the old physical writer—not the unknown network outcome—
            # provides its exact scoped disposition.
            reply=witness('source-reply',q,left.w('allocate') if q else None)
            if mode=='stale-key' and reply:
                b=bytearray.fromhex(reply);b[2]=11;reply=b.hex()
            heard=radio_send(r,'7.625','C','J',reply,mode=='reply-lost')
            selected=follower('actual-read',heard)
            if mode=='revoked':left.w('live-permission',False)
            result=left.w('commit',heard,left.grant) if selected=='apply-live' else None
            left.result=follower('writer-reply',result)
            left.new=follower
            left.selection=selected
            right.repair()
            complete=left.local_complete(r,'8.125'),right.local_complete(r,'8.25')
            assert complete[1]
            assert left.cross(r,'9.375',True) is None and right.cross(r,'9.5',True) is None
            assert route('overlap')==(0,3)
            assert not gate(left.cross(r,'10.625',False))
            done=gate(right.cross(r,'11.625' if cross=='tight' else '11.75',False))
            expected=mode=='success' or (prior and mode=='revoked')
            assert complete[0]==expected
            assert done==(expected and cross!='tight')
            if done:
                assert route('release')==(1,) and route('overlap')==(1,4)
            else:
                assert route('overlap')==(0,3)
            ledger=left.w('audit')[1]
            assert len(ledger)==int(prior or expected)
            if ledger:assert ledger[0][1]==(1 if prior else 2)
            return complete,done,left.audit(),right.audit(),route('read'),tuple(r.tape)
    finally:
        r.close();v.stdin.close();v.stdout.close()
        assert v.wait(timeout=4)==0

def main():
    n=local=end=0
    for prior,other,mode,cross in product((False,True),(False,True),MODES,('tight','separate')):
        with TemporaryDirectory() as d:
            a,b=(Path(d)/x for x in ('candidate','control'))
            a.mkdir();b.mkdir()
            first=trial(a,prior,other,mode,cross,'checked')
            assert first==trial(b,prior,other,mode,cross,'direct')
        n+=1
        local+=first[0][0]
        end+=first[1]
    assert (n,local,end)==(48,12,6)
    print('48 native paired rechecks; 12 renewed exact local completions; 6 shared releases')
    print('read loss, reply loss, stale identity or charged inclusive capacity keep the affected duty held')
    print('revoked physical permission prevents a fresh effect, but not publication of an old exact result')
    print('another island retains useful work throughout; local request generated without a fleet planner')
if __name__=='__main__':main()
