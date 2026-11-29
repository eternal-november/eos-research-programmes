from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import subprocess
import sys
from plan import CASES,solve,step

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"inputs"))
from coordinator import plant,open_db

def arm(path,e,budget,requests,scope,bound):
    path.mkdir()
    p,coord,other=[path/t for t in ("plant","coord","other")]
    assert plant(p,"start")==plant(other,"start","side")=="ready"
    with closing(sqlite3.connect(p)) as c,c:c.execute("update plant set p=2,f=2")
    prog=solve(scope,bound)
    assert prog is not None
    with subprocess.Popen([sys.argv[1],str(budget)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as wire:
        def send(t,x):
            wire.stdin.write(f"{t} {x}\n")
            wire.stdin.flush()
            q,tx,rx=wire.stdout.readline().split()
            return q,(int(tx),int(rx))
        assert send(0,"D")==("D",(1,1))
        before=(2,2,0);maxgap=0
        symbol_history=[plant(p,"observe")]
        seen=[]
        db=[]
        links=None
        for t in range(5):
            if t in (1,2):assert plant(p,"replace",t,3)=="replaced"
            obs=None
            if t in requests:
                state=symbol_history[t-1]
                assert state[0]==t-1
                _,_,u,v=state
                code=str(3*u+v)
                q,usage=send(t,code)
                assert q in (code,"-") and usage[0]==usage[1]
                db.append((t,q,usage))
                if q!="-":
                    obs=divmod(int(q),3)
                    seen.append(t)
            assert (t in scope)==(obs is not None)
            if t:
                assert obs in links,(t,obs,list(links),scope,db,e)
                prog=links[obs]
            c,links=prog
            permit=plant(p,"lease")
            assert permit[0]==t and permit[2]==3
            r=subprocess.run([sys.executable,"-B",str(ROOT/"inputs"/"coordinator.py"),
                 *map(str,(coord,p,t,permit[1],c,int(t==e),"direct",1))],capture_output=True,text=True)
            assert r.returncode==73 and not r.stdout,r.stderr
            actual=plant(p,"observe")
            assert actual[:2]==[t+1,permit[1]]
            symbol_history.append(actual)
            before=step(before,c,t==e)
            assert before[:2]==tuple(actual[2:])
            maxgap=max(maxgap,abs(before[2]))
            if t==1:assert plant(other,"apply",0,0,1,0,"direct")==[0,0,-1,1]
        assert tuple(seen)==scope and links=={None:()}
        assert before[:2]==(0,0) and maxgap<=bound
        assert tuple(plant(p,"evaluate")[0][:3])==before
        assert plant(other,"observe")[2:]==[0,0]
        with closing(open_db(coord)) as c:assert c.execute("select count(*) from replies").fetchone()==(0,)
        wire.stdin.close();assert wire.wait()==0
    return maxgap,db

def main():
    declarations=[(4,(2,3,4),(2,3,4),4),(3,(2,3,4),(2,3),12),(3,(2,4),(2,4),6)]
    with TemporaryDirectory() as t:
        for i,(budget,req,scope,bound) in enumerate(declarations):
            traces=[arm(Path(t)/f"{i}-{e}",e,budget,req,scope,bound) for e in CASES]
            assert max(g for g,_ in traces)==bound
            if i==1:
                assert all(db[-1]==(4,"-",(3,3)) for g,db in traces)
            print(budget,req,scope,bound,"6 native worlds")
    print("18/18 old diagnostics and separate local duties; actual byte debits and due callbacks")
if __name__=="__main__":main()
