"""One actual shared-rail clearance can invalidate separate path maxima."""
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction as F
from itertools import product
import subprocess,sqlite3,sys
from envelope import repair,release,at,grid
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H/'source'))
from radio_io import Radio

def issue(db,hold,retire):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        if retire:c.execute("update duty set epoch=epoch+1,permitted=0")
        else:c.execute("update duty set epoch=epoch+1,appointment=?,permitted=1",(hold,))

def run(old,heard,threshold,due,stale,baseline):
    p=subprocess.Popen([H/'rail'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    r=Radio(4);actual=[]
    def act(c):
        print(c,file=p.stdin,flush=True);z=p.stdout.readline().strip()
        assert z;actual.append((c,z));return z
    def drive(t,a,b):
        z=act("p "+" ".join(str(float(x)) for x in (t,a,b)))
        assert tuple(map(float,z.split()))==tuple(map(float,(t,a,b)))
    try:
        with TemporaryDirectory() as td:
            z=Path(td)/'schedule'
            with sqlite3.connect(z) as c:
                c.executescript("create table duty(epoch int,appointment int,permitted int);insert into duty values(0,0,0);"
                                "create table held(t text);")
            assert r.send('.125','Side','Far',b'OLD')[:3]==(1,1,b'OLD')
            drive(1,1,3)
            spec=[sys.executable,'-B',__file__,str(z),str(int(old))]
            subprocess.run(spec+['0'],check=True)
            wire=b'H' if old else b'F'
            note=r.send('1.125','P','B',wire,not heard)
            assert note[0]==1 and (note[2] is None)!=heard
            # A lost old appointment notice safely retains both possible
            # histories by choosing the schedule for the stronger old duty.
            hold=F(2) if note[2]!=b'F' else None
            ks=tuple(F(t,4) for t in range(4,17));start=(1,3);end=(3,5)
            if baseline:
                m=grid((4,12),(12,20),12,4,8,4 if hold else None)
                pth=[(t,F(a,4),F(b,4)) for t,(a,b) in zip(ks,m)]
            else:pth=repair(start,end,ks,2,hold)
            planned=release(pth,threshold)
            assert planned is not None
            if hold:
                assert at(pth,2)==(1,3)
                naive=repair(start,end,ks,2,hold,True)
                if threshold==5:
                    assert release(naive,threshold)==2 and planned==F(5,2)
                # An independently feasible leading pair cannot issue a
                # joint motion that violates physical clearance. No axis moves.
                x,y=at(naive,F(5,4))
                assert act(f"p 1.25 {float(x)} {float(y)}")=='refused'
            applied=None
            if stale:subprocess.run(spec+['1'],check=True)
            for t in sorted(set(ks[1:])|({planned} if planned>1 else set())):
                a,b=at(pth,t);drive(t,a,b)
                if old and t==2:assert b==3
                if t==planned and t<=due:
                    with sqlite3.connect(z) as c:
                        c.execute("begin immediate")
                        epoch,_,allowed=c.execute("select * from duty").fetchone()
                        if epoch==1 and allowed:
                            assert act('l '+str(float(threshold)))=='held'
                            c.execute("insert into held values(?)",(str(t),))
                            applied=t
            assert at(pth,F(4))==end
            assert r.send('4.25','A','Far',b'G')[:3]==(1,1,b'G')
            with sqlite3.connect(z) as c:assert tuple(c.execute("select * from held"))==(() if applied is None else ((str(applied),),))
            return planned,applied,tuple(r.tape),tuple(actual)
    finally:
        p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close();r.close()

def main():
    n=0
    for hold,heard,q,deadline,stale in product((0,1),(0,1),(F(5),F(6)),(F(2),F(3)),(0,1)):
        a=run(hold,heard,q,deadline,stale,False);b=run(hold,heard,q,deadline,stale,True)
        assert a==b
        want=1+(q-4)/2+(1 if hold or not heard else 0)
        assert a[0]==want
        assert a[1]==(want if want<=deadline and not stale else None)
        n+=2
    print(n,'native schedule and whole-grid comparisons under actual current appointment scope')
    print('independent path maxima can violate same-rail clearance; coupled maximum remains feasible')
    print('loss can postpone release while both existing physical jobs and diagnosis still finish')
if __name__=='__main__':
    if len(sys.argv)>1:issue(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
    else:main()
