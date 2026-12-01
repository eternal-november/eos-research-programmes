"""End-to-end no-fault comparator on the same effect writers and broker."""
from contextlib import ExitStack
from pathlib import Path
from subprocess import Popen,PIPE
import sys,json
from run_maps import joined,wire

ROOT=Path(__file__).resolve().parent
first=joined.first
from islands import Port

def trial(root,kind,tail):
    with ExitStack() as S:
        r=first.Radio(6)
        S.callback(r.close)
        p=Popen([str(first.ROOT/'vda/accepted_extension'),'serve'],
                stdin=PIPE,stdout=PIPE,text=True)
        def reap():
            p.stdin.close()
            p.stdout.close()
            assert p.wait(timeout=4)==0
        S.callback(reap)
        def shared(x):
            print(x,file=p.stdin,flush=True)
            return tuple(map(int,p.stdout.readline().split()))
        assert shared('grant')==(1,3,3)
        assert shared('overlap')==(0,3)
        gate=S.enter_context(first.pair_gate(root))
        records=[]; old=[]
        assert wire(r,'3.875','C','P','4c')=='4c'
        assert wire(r,'4','B','Side','52')=='52'
        for source,role,owner,receiver,local_t in ((7,'left','J','C','8.125'),(9,'right','A','B','8.25')):
            d=root/role;d.mkdir()
            writer=S.enter_context(Port(d,'writer',[str(source)]))
            local=S.enter_context(Port(d,'route',['route',str(source),kind]))
            with Popen([sys.executable,'-I',str(ROOT/'nominal_actor.py'),str(source)],
                       cwd=d,stdin=PIPE,stdout=PIPE,text=True) as a:
                assert json.loads(a.stdout.readline())==['attempt',source,12,1]
                answer=writer('initial-effect')
                print(json.dumps(answer),file=a.stdin,flush=True)
                publication=json.loads(a.stdout.readline())
                a.stdin.close()
                assert a.wait(timeout=4)==0
            assert publication==answer
            delivered=wire(r,local_t,owner,receiver,publication)
            assert local('peer-receipt',delivered)=='release'
            record=writer('audit')[1]
            assert len(record)==1 and record[0][:3]==[40,1,answer]
            records.append((owner,publication));old.append(tuple(record[0][:3]))
        assert not gate(wire(r,'10.625',records[0][0],'Far',records[0][1]))
        assert shared('overlap')==(0,3)
        assert gate(wire(r,'11.75',records[1][0],'Far',records[1][1]))
        assert shared('release')==(1,) and shared('overlap')==(1,4)
        details=tail(r,shared,True,kind)
        return ((True,True),True,*old,shared('read'),tuple(r.tape),details)
