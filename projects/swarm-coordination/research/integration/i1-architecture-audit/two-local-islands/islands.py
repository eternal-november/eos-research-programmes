"""Actual separated role processes; no online planner or referee input to policy."""
from contextlib import ExitStack,contextmanager
from itertools import product
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
import json,sys
from replay import Port,Radio,radio_send
from machine import GRANT,NEW,Frame,ROOT

HERE=Path(__file__).resolve().parent

@contextmanager
def pair_gate(root):
    with Popen([sys.executable,'-I',str(HERE/'pair_gate.py')],cwd=root,
               stdin=PIPE,stdout=PIPE,text=True) as p:
        def call(x):
            print(json.dumps(x),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        try:yield call
        finally:
            p.stdin.close()
            assert p.wait(timeout=4)==0
            p.stdout.close()

class Island:
    def __init__(self,root,src,names,kind,stack):
        root.mkdir()
        self.id=src;self.a,self.b,self.auth=names
        self.root=root
        self.w=stack.enter_context(Port(root,'writer',[str(src)]))
        self.old=stack.enter_context(Port(root,'old',['old',str(src),kind]))
        self.new=stack.enter_context(Port(root,'new',['new',str(src),kind]))
        self.recv=stack.enter_context(Port(root,'route',['route',str(src),kind]))
        self.key=src,12,1
    def boot_failure(self,prior):
        # Actual old primary process dies after issuing its own request,
        # before any response. The native source has independently kept
        # the completed effect or has no earlier physical effect.
        cwd=self.root/'primary';cwd.mkdir()
        with Popen([sys.executable,'-I',str(HERE/'primary.py'),str(self.id)],
                    cwd=cwd,stdin=PIPE,stdout=PIPE,text=True) as p:
            assert json.loads(p.stdout.readline())==['attempt',*self.key]
            if prior:assert self.w('initial-effect')
            p.terminate()
            assert p.wait(timeout=3)<0
            p.stdin.close();p.stdout.close()
        self.bind=self.old('locally-observed',self.w('allocate'))
        assert self.bind
        assert self.w('old-fenced') is None
    def local_status(self,r,t,miss):
        self.seen=radio_send(r,t,self.a,self.b,self.bind,miss)
    def local_grant(self,r,t):
        assert self.w('live-permission',True) in (True,False)
        out=Frame(GRANT,*self.key,NEW,1).wire().hex()
        self.grant=radio_send(r,t,self.auth,self.b,out)
    def repair(self):
        self.selection=self.new('decide',self.seen,self.grant)
        ans=self.w('commit',self.seen,self.grant) if self.selection=='apply-live' else None
        self.result=self.new('writer-reply',ans)
        tuples=self.w('audit')[1]
        assert len(tuples)<=1
        if self.result:assert self.result==tuples[0][2]
    def local_complete(self,r,t):
        delivered=radio_send(r,t,self.b,self.a,self.result)
        return self.recv('peer-receipt',delivered)=='release'
    def cross(self,r,t,erased):
        return radio_send(r,t,self.b,'Far',self.result,erased)
    def audit(self):
        return self.selection,self.new('local-publication-status'),self.w('audit')

def trial(root,p0,p1,fault,cross,kind):
    r=Radio(6)
    proc=Popen([str(ROOT/'vda/accepted_extension'),'serve'],stdin=PIPE,stdout=PIPE,text=True)
    def route(x):
        print(x,file=proc.stdin,flush=True)
        return tuple(map(int,proc.stdout.readline().split()))
    try:
        with ExitStack() as S:
            left=Island(root/'island-a',7,('C','J','P'),kind,S)
            right=Island(root/'island-b',9,('B','A','Side'),kind,S)
            gate=S.enter_context(pair_gate(root))
            assert route('grant')==(1,3,3)
            assert route('overlap')==(0,3)
            # No packet can reach the shared route during the partition.
            # Both local device/permission domains remain reachable.
            assert r.send('3.875','C','P',b'L')[2]==b'L'
            assert r.send('4','B','Side',b'R')[2]==b'R'
            left.boot_failure(p0);right.boot_failure(p1)
            left.local_status(r,'5.125',fault=='left')
            right.local_status(r,'5.25',fault=='right')
            left.local_grant(r,'6.375')
            right.local_grant(r,'6.5')
            left.repair();right.repair()
            progress=(left.local_complete(r,'8.125'),right.local_complete(r,'8.25'))
            assert progress==(fault!='left',fault!='right')
            assert left.cross(r,'9.375',True) is None
            assert right.cross(r,'9.5',True) is None
            assert not gate(None) and route('overlap')==(0,3)
            # Rejoin does not create a fleet leader. The shared gate sees
            # the actual receipts in the booked distinct receive windows.
            a=left.cross(r,'10.625',cross=='still-partitioned')
            assert not gate(a)
            assert route('overlap')==(0,3)
            b=right.cross(r,'11.625' if cross=='full-window' else '11.75',
                          cross=='still-partitioned')
            both=gate(b)
            assert both==(a is not None and b is not None)
            if both:
                assert route('release')==(1,)
                assert route('overlap')==(1,4)
            else:assert route('overlap')==(0,3)
            expected=fault=='none' and cross=='separate'
            assert both==expected
            return progress,both,left.audit(),right.audit(),route('read'),tuple(r.tape)
    finally:
        r.close()
        proc.stdin.close()
        proc.stdout.close()
        assert proc.wait(timeout=4)==0

def main():
    success=both_local=n=0
    local_classes={}
    for a,b,fault,cross in product((False,True),(False,True),('none','left','right'),
                                   ('separate','full-window','still-partitioned')):
        with TemporaryDirectory() as t:
            x,y=(Path(t)/m for m in ('compiled','direct'));x.mkdir();y.mkdir()
            one=trial(x,a,b,fault,cross,'checked')
            assert one==trial(y,a,b,fault,cross,'direct')
        # Each live-owed positive completes a physical local effect after
        # the scoped primary failure, not just reads a cached old result.
        for prior,index,local in ((a,2,one[0][0]),(b,3,one[0][1])):
            signature=one[index]
            selection,_,actual=signature
            k=(index,prior,fault==('left' if index==2 else 'right'))
            assert local_classes.setdefault(k,(signature,local))==(signature,local)
            if not prior and local:
                assert selection=='apply-live' and len(actual[1])==1 and actual[1][0][1]==NEW
            if prior:assert len(actual[1])==1 and actual[1][0][1]!=NEW
        both_local+=all(one[0]);success+=one[1];n+=1
    assert (n,both_local,success,len(local_classes))==(36,12,4,8)
    print('36 native paired disconnected-island scenarios; 12 both locally complete before reconnect; 4 shared releases')
    print('no shared-route release on one receipt; a charged inclusive receive cutoff still binds at rejoin')
    print('actual primary exits on both physical sources; fresh local effects and exact old history survived, with both independent diagnostics')

if __name__=='__main__':main()
