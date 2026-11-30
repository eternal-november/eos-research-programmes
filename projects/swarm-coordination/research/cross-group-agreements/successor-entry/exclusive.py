"""An affordable contingent agreement is not a lawful remote act after loss."""
import sqlite3,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from live import Radio,HERE

ROUTES=('C','D')
VALUES={'C':(6,1,0),'D':(8,1,1)}

def appoint(db,r):
    with sqlite3.connect(db) as q:
        q.execute("begin immediate")
        q.execute("update role set current=?,epoch=epoch+1",(r,))

def read(db):
    with sqlite3.connect(db) as q:
        return q.execute("select epoch,current from role").fetchone()

def execution(choice,visible,delegate,changed,exact=False):
    n=Radio(8);p=subprocess.Popen([HERE/'berth'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    motion=[]
    def drive(a):
        motion.append(a);print(a,file=p.stdin,flush=True);return p.stdout.readline().strip()
    try:
        with TemporaryDirectory() as tmp:
            db=Path(tmp)/"current.sqlite"
            with sqlite3.connect(db) as c:
                c.executescript("create table role(epoch int,current text);insert into role values(0,'');"
                                "create table armed(r text primary key);create table effects(r text unique,b int,c int,d int);")
            assert drive('o')=='old'
            assert n.send('.08','Side','Far',b'OLD')[:3]==(1,1,b'OLD')
            # Send the conditional, exclusive authorization while there is
            # still clock/capacity slack. Each operator sees its own approved
            # future terms; no proof of which later scope is predeclared.
            for j,a in enumerate(ROUTES):
                fact=n.send(str(.10+j*.01),'B','J',a.encode())
                assert fact[:3]==(1,1,a.encode()) and VALUES[a][1]>0
                vote=n.send(str(.105+j*.01),a if a=='C' else 'Private','J',b'Y')
                assert vote[:3]==(1,1,b'Y')
                with sqlite3.connect(db) as c:c.execute("insert into armed values(?)",(a,))
            assert drive('p')=='prepared'
            subprocess.run([sys.executable,'-B',__file__,str(db),choice],check=True)
            mode=n.send('.25','P','B',choice.encode(),not visible)
            assert mode[0]==1
            # No hidden input, ignored direction or sender log enters B's observation.
            local=('OLD-paid','two-preauthorized-options',mode[2])
            if delegate:
                accepted=n.send('.27','B','J',b'E')
                assert accepted[:3]==(1,1,b'E')
                epoch,selected=read(db)
                if exact:
                    # Separate full two-route admissibility reference.
                    with sqlite3.connect(db) as c:
                        arms={x[0] for x in c.execute("select r from armed")}
                    selected=next(iter({selected}&arms),None)
            elif mode[2] is not None:
                selected=mode[2].decode()
                epoch=1
            else:
                selected=None
                if exact:
                    scope=set(ROUTES)
                    assert not set.intersection(*[{x} for x in scope])
            if changed:
                changed_to='D' if choice=='C' else 'C'
                subprocess.run([sys.executable,'-B',__file__,str(db),changed_to],check=True)
            if selected is not None:
                with sqlite3.connect(db) as c:
                    c.execute("begin immediate")
                    now,current=c.execute("select epoch,current from role").fetchone()
                    armed=c.execute("select r from armed where r=?",(selected,)).fetchone()
                    if now!=epoch or current!=selected or armed is None:selected=None
                    else:
                        assert drive(selected.lower())==selected.lower()
                        c.execute("insert into effects values(?,?,?,?)",(selected,*VALUES[selected]))
            assert n.send('.65','Side','B',b'G')[:3]==(1,1,b'G')
            with sqlite3.connect(db) as c:
                assert list(c.execute("select * from effects"))==([] if selected is None else [(selected,*VALUES[selected])])
            return selected,local,tuple(n.tape),tuple(motion)
    finally:
        p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close();n.close()

def main():
    count=0
    for a,delivery,local,stale in product(ROUTES,(0,1),(0,1),(0,1)):
        x=execution(a,delivery,local,stale);y=execution(a,delivery,local,stale,True)
        assert x==y
        assert x[0]==(a if not stale and (local or delivery) else None)
        count+=2
    x=execution('C',False,False,False);y=execution('D',False,False,False)
    assert x[1]==y[1] and x[0] is y[0] is None
    print(count,'native runs: both known-world settlements are legal and no remote lawful choice is common after loss')
    print('authorized contingent command permits local selection without the lost role packet')
    print('scope change after local read still fences effect; the old physical crossing and report remain')
if __name__=='__main__':
    if len(sys.argv)>1:appoint(*sys.argv[1:])
    else:main()
