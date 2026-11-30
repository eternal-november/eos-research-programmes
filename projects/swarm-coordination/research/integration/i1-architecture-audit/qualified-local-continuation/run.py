"""Dispatch the same compiled table on a berth and an annular formation."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from fractions import Fraction as F
import sqlite3,sys,subprocess
from episode import Cursor,serialized,Reject
from kernel import image,Direct,choose
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE/'gauge'),str(HERE/'radio_source')]
from active import path0,branch
from radio_io import Radio

def write(p,arm,grant):
    with sqlite3.connect(p) as c:
        c.execute("begin immediate")
        c.execute("update scope set epoch=epoch+1,side=?,permitted=?",(arm,grant))

def get(p):
    with sqlite3.connect(p) as c:return c.execute("select epoch,side,permitted from scope").fetchone()

def runtime(img,direct):
    return Direct() if direct else Cursor.load(serialized(img.scope,img.nodes),img.digest)

def perform(img,which,real,local_eligible,preapprove,forwarded,stale,direct):
    rf=Radio(4)
    program=[HERE/'berth'/'berth'] if which=='berth' else [HERE/'gauge'/'gauged_plant',('plus','minus')[real],'6.5']
    p=subprocess.Popen(program,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    tape=[]
    def plant(cmd):
        print(cmd,file=p.stdin,flush=True)
        raw=p.stdout.readline().strip()
        assert raw;tape.append((cmd,raw));return raw
    try:
        with TemporaryDirectory() as td:
            db=Path(td)/'source.sqlite'
            with sqlite3.connect(db) as c:
                c.execute("create table scope(epoch int,side int,permitted int)")
                c.execute("insert into scope values(0,?,0)",(real,))
                c.execute("create table done(arm int primary key)")
            # The grant resides at the actual port; a separate local process
            # instantiates the scoped choice on its own evidence and permits.
            subprocess.run([sys.executable,'-B',__file__,str(db),str(real),str(int(preapprove))],check=True)
            prior=rf.send('.05','Private','J',b'E' if preapprove else b'N')
            install=prior[2]==b'E'
            epoch=get(db)[0]
            if which=='berth':
                assert plant('o')=='old'
                assert plant('p')=='prepared'
                # Registry visibility is a local power, not remote evidence.
                measured=get(db)[1] if local_eligible else None
            else:
                h=F(1,2);tau=F(3,4);eps=F(1,4)
                sample=None
                for t,a,b in path0(h,tau,eps)[1:]:
                    raw=tuple(map(float,plant(' '.join(map(str,map(float,(t,a,b))))).split()))
                    assert raw[:3]==tuple(map(float,(t,a,b)))
                    if t==eps/2:sample=F(raw[5]).limit_denominator(1000)
                # With broad gauge tolerance the shared reading 6 is
                # admissible under both signs; no qualified side is returned.
                assert sample in (F(23,4),F(25,4))
                if not local_eligible:sample=F(6)
                possible=[i for i,v in enumerate((F(23,4),F(25,4))) if abs(sample-v)<=F(1,4)]
                measured=possible[0] if len(possible)==1 else None
            data=b'?' if measured is None else bytes([measured])
            seen=rf.send('.75','P','B',data,not forwarded)
            remote=seen[2][0] if seen[2] in (b'\0',b'\1') else None
            # Deliberately do not use the evaluator's world or a solved
            # action at the adapter boundary, only typed arrived values.
            ctl=runtime(img,direct)
            act=choose(ctl,install,remote)
            effective=act; local=None
            if act=='delegate':
                local=runtime(img,direct)
                effective=choose(local,False,measured)
            advertised=int(effective[-1]) if effective.startswith('take') else None
            if stale:subprocess.run([sys.executable,'-B',__file__,str(db),str(real),'0'],check=True)
            with sqlite3.connect(db) as c:
                c.execute("begin immediate")
                now,side,authorized=c.execute("select * from scope").fetchone()
                allowed=advertised is not None and now==epoch and side==advertised and (act!='delegate' or authorized)
                if which=='berth':
                    if allowed:assert plant(('c','d')[advertised])==('c','d')[advertised]
                else:
                    b=F(25,4);t=F(3,4)   # reached b=6+t-h exactly
                    if allowed:
                        succ=branch(('plus','minus')[advertised],F(1,2),t,b,True)
                        assert succ is not None
                    else:
                        succ=[(1,1,F(13,2)),(3,1,F(13,2))]
                    for q,z,w in succ:
                        raw=tuple(map(float,plant(' '.join(map(str,map(float,(q,z,w))))).split()))
                        assert raw[:3]==tuple(map(float,(q,z,w)))
                    assert succ[0][0]==1 and succ[0][1]==1
                actual=advertised if allowed else None
                if actual is not None:c.execute("insert into done values (?)",(actual,))
                assert tuple(c.execute("select arm from done"))==((),((actual,),))[actual is not None]
            ctl.cross(3,('actually-finished',actual));assert ctl.action(3)=='diagnostic'
            if local:
                local.cross(3,('actually-finished',actual));assert local.action(3)=='diagnostic'
            assert rf.send('3.25','Side','Far',b'G')[:3]==(1,1,b'G')
            for m in (ctl,local):
                if m:m.cross(4,('G',True));assert m.action(4)=='done'
            return act,effective,actual,tuple(rf.tape),tuple(tape)
    finally:
        p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close();rf.close()

def main():
    img=image();counts=[0,0];n=0
    for model,j,local,grant,forward,stale in product(('berth','gauge'),range(2),(False,True),(False,True),(False,True),(False,True)):
        a=perform(img,model,j,local,grant,forward,stale,False)
        b=perform(img,model,j,local,grant,forward,stale,True)
        assert a==b
        assert a[2]==(j if local and (grant or forward) and not stale else None)
        if not forward and a[2] is not None:counts[model=='gauge']+=1
        n+=2
    print(img.digest,len(img.nodes),'single runtime table for both source adapters')
    print(n,'exact direct/native comparison runs; loss with installed conditional response completes in',counts,'per-source scenario counts')
    print('ambiguity or a changed scope leaves new work unsettled; old crossing/traverse and diagnostic finish')
if __name__=='__main__':
    if len(sys.argv)>1:write(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
    else:main()
