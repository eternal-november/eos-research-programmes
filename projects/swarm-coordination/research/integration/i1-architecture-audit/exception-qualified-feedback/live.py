from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,subprocess,sys
from pilot import action,symbol,step
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/"inputs"))
from coordinator import plant,open_db

def arm(PathX,e,copies,losses):
    PathX.mkdir()
    p,j,side=[PathX / t for t in ("p","j","side")]
    assert plant(p,'start')==plant(side,'start','side')=='ready'
    with closing(sqlite3.connect(p)) as c,c:c.execute('update plant set p=2,f=2')
    sched=[];observed=[tuple(plant(p,'observe')[2:])]
    base=(2,2,0);actual=base
    maxgap=0
    reports=[]
    with subprocess.Popen([sys.argv[1],str(1+copies)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        def send(t,key,live=True):
            proc.stdin.write(f'{t} {int(live)} {key}\n')
            proc.stdin.flush()
            tok,tx,rx=proc.stdout.readline().split()
            return tok,int(tx),int(rx)
        assert send(0,'D')==('D',1,1)
        counter=None
        for t in range(5):
            if t in (1,2):assert plant(p,'replace',t,3)=='replaced'
            if t>=2:
                s=t-2
                noerase=step((*observed[s],0),sched[s],False)[:2]
                check=noerase!=observed[s+1]
                recv=False
                if check:
                    assert counter is None # at most one informative erased command in this fixture
                    counter=0
                    for c in range(copies):
                        ok=c not in losses
                        q,b,d=send(t,'E',ok)
                        counter+=int(ok)
                        assert (q,b,d)==(('E' if ok else '-'),2+c,1+counter)
                        reports.append((t,q,b,d))
                        recv=recv or q=='E' 
                base=step(base,sched[s],recv)
                if len(losses)<copies:assert base[:2]==observed[s+1]
            c=action(symbol(base[:2]),sched[-1] if sched else -1)
            permit=plant(p,'lease');assert permit[0]==t and permit[2]==3
            r=subprocess.run([sys.executable,'-B',str(root/'inputs'/'coordinator.py'),*map(str,(j,p,t,permit[1],c,int(e==t),'direct',1))],capture_output=True,text=True)
            assert r.returncode==73 and not r.stdout
            sched.append(c)
            x=plant(p,'observe');assert x[:2]==[t+1,permit[1]]
            observed.append(tuple(x[2:]))
            actual=step(actual,c,t==e)
            assert actual[:2]==observed[-1]
            maxgap=max(maxgap,abs(actual[2]))
            if t==1:assert plant(side,'apply',0,0,1,0,'direct')==[0,0,-1,1]
        proc.stdin.close()
        assert proc.wait()==0
    assert tuple(plant(p,'evaluate')[0][:3])==actual
    assert plant(side,'observe')[2:]==[0,0]
    with closing(open_db(j)) as conn:assert conn.execute('select count(*) from replies').fetchone()==(0,)
    return actual,maxgap,reports

def main():
    oldest=0
    with TemporaryDirectory() as d:
        for copies,patterns in ((1,((),)),(2,((),(0,),(1,)))):
            for loss in patterns:
                for e in (-1,0,1,2,3,4):
                    q,g,r=arm(Path(d)/f"{copies}-{loss}-{e}",e,copies,loss)
                    assert q[:2]==(0,0) and g<=4 and len(r)<=copies
                    oldest+=1
        q,g,r=arm(Path(d)/'lost-single',1,1,(0,))
        assert q==(0,1,7) and g==7 and r==[(3,'-',2,1)]
        q,g,r=arm(Path(d)/'lost-both',1,2,(0,1))
        assert q==(0,1,7) and g==7 and r==[(3,'-',2,1),(3,'-',3,1)]
    print(f"{oldest} positive same-execution native cases, old diagnostic and independent side kept")
    print("single charged loss at due cut breaks one-copy default; two attempts survive one loss")
    print("shared omission of both charged attempts gives identical receiver silence and non-stop")
if __name__=='__main__':main()
