"""Run the actual old role/receipt flows and a live onboard survey in one tape."""
from pathlib import Path
from fractions import Fraction as Q
from tempfile import TemporaryDirectory
from contextlib import closing
from subprocess import Popen,PIPE
from itertools import product
import json,sqlite3,sys
BASE=Path(sys.argv[1]).resolve()
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE/'held'),str(BASE/'foot/maze'),str(HERE.parent/'swarm-i1-isolated-transfer')]
import _while_partitioned as old
from relay_slot_solver import published
import world as w

# These constants describe the plant, not the selected actor's observations.
HOME,GOAL=(0,3),(0,2)
PANELS=tuple(w.panel(e) for e in (((0,2),(0,3)),((0,2),(1,2))))
def measure(pos,scene):
    return [w.ray(pos,((x+b)/2,(a+y)/2),w.walls+scene)[1] for _,(x,b,a,y) in PANELS]

def replay(folder,case,arm):
    a,b,reply,world,mode,late=case
    def during(r,route):
        wire=old.radio_send(r,'9.625','P','J','570c01040103')
        assert wire and route('read')[0]==1
        now=HOME; ledger=[]; sensor={}; obs=[]
        with Popen([sys.executable,'-I',str(HERE/'onboard.py'),str(BASE),arm],cwd=folder,
                   stdin=PIPE,stdout=PIPE,text=True) as p,\
             closing(sqlite3.connect(folder/'survey.sqlite')) as db:
            db.execute('create table progress(c int primary key,x int,y int)')
            def step(x):
                print(json.dumps(x),file=p.stdin,flush=True)
                return json.loads(p.stdout.readline())
            assert step(['P','J',wire])=='ready'
            for t in range(7):
                scene=(PANELS[world],) if t>=2 else ()
                sensor[t]=(t,now,measure(now,scene))
                delivery={'timely':2,'retimed':3,'too-late':4,'lost':None,'stale':2}[mode]
                evidence=sensor[1 if mode=='stale' else 2] if delivery==t else None
                if evidence:obs.append(evidence)
                q=tuple(step([t,now,evidence]))
                if t==0:assert q in (HOME,(0,4)) # installed prefix certificate
                if t==6:
                    assert q==now
                    break
                if q!=now:
                    settled_scene=(PANELS[world],) if t+1>=2 else ()
                    assert q in w.base[now] and not w.block(now,q,w.walls+settled_scene,w.R)
                    ledger.append((t+1,q))
                    with db:db.execute('insert into progress values(?,?,?)',(t+1,*q))
                now=q
            p.stdin.close();assert p.wait(timeout=5)==0;p.stdout.close()
            assert [tuple(row) for row in db.execute('select c,x,y from progress order by c')]==[(i,*u) for i,u in ledger]
        return now==GOAL,tuple(ledger),tuple(obs)
    def settle(r,route,opened,kind):
        # The same earlier sender booking from the prior joined benchmark;
        # even a local visit at cut 6 does not give an early free send.
        with closing(sqlite3.connect(folder/'survey.sqlite')) as db:
            x=db.execute('select x,y from progress order by c desc limit 1').fetchone()
        slots=(Q('11.875'),) if x==GOAL and late else ()
        t=published(slots,()) if slots and arm=='actual-cops' else next(iter(slots),None)
        packet=old.radio_send(r,str(float(t)),'J','P','580c01040201') if t else None
        return opened,tuple(route('read')),packet
    rec=old.trial(folder,a,b,reply,'separate','checked' if arm=='checked' else 'direct',settle,during)
    assert rec[0][1] and rec[0][0]==rec[1]==(reply=='success')
    return rec

def pair(r):
    k,(prior,reply,j,cue,late)=r
    with TemporaryDirectory() as d:
        arms={}
        for arm in ('checked','direct','actual-cops'):
            p=Path(d)/arm;p.mkdir()
            arms[arm]=replay(p,(*prior,reply,j,cue,late),arm)
        base=arms['checked']; direct=arms['direct']; ext=arms['actual-cops']
        # Ties in service and exact source/wire charges; equally short paths
        # can differ in intermediate steps.
        assert base==direct
        assert base[:7]==ext[:7] and base[-1][0]==ext[-1][0]
        done,ledger,obs=base[-1]
        assert done==(cue in ('timely','retimed')) and bool(base[-2][2])==(done and late)
    return json.dumps(dict(i=k,prior=prior,old=reply,panel=j,cue=cue,publication_slot=late,
          moves=ledger,local=done,report=base[-2][2],prior_release=base[1]))

def main():
    which=list(product(((False,True),(True,False)),('success','reply-lost'),
                   range(2),('timely','retimed','too-late','lost','stale'),(True,False)))
    import os
    n=int(os.getenv('REACTIVE_JOBS','1'))
    if n>1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(n) as e:
            for line in e.map(pair,enumerate(which)):print(line,flush=True)
    else:
        for item in enumerate(which):print(pair(item),flush=True)
    assert len(which)==80
    with TemporaryDirectory() as d:
        x=replay(Path(d),(True,False,'success',0,'retimed',True),'wait')
        assert not x[-1][0] and not x[-2][2] and x[1]
    print('wait at first clear waypoint misses the four-move branch on a cut-3 cue')
if __name__=='__main__':main()
