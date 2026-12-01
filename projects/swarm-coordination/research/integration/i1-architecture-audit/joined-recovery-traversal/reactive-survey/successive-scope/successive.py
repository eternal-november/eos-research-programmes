"""Run the actual old role/receipt flows and a live onboard survey in one tape."""
from pathlib import Path
from fractions import Fraction as Q
from tempfile import TemporaryDirectory
from contextlib import closing
from subprocess import Popen,PIPE,run,TimeoutExpired
from itertools import product
import json,sqlite3,sys,hashlib
BASE=Path(sys.argv[1]).resolve()
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(BASE/'held'),str(BASE/'foot/maze'),str(HERE.parent/'swarm-i1-isolated-transfer')]
import _while_partitioned as old
from relay_slot_solver import published
import world as w

from survey_card import configure, reads
def replay(folder,card,case,arm):
    HOME,WAY,GOAL,PANELS,_,_=configure(w,BASE,card)
    def measure(pos,scene):
        return reads(w,PANELS,pos,scene)
    a,b,reply,first,second,mode,late=case
    def during(r,route):
        wire=old.radio_send(r,'9.625','P','J','570c01040103')
        assert wire and route('read')[0]==1
        now=HOME; ledger=[]; sensor={}; obs=[]
        with Popen([sys.executable,'-I',str(HERE/'actor.py'),str(BASE),arm],cwd=folder,
                   stdin=PIPE,stdout=PIPE,text=True) as p,\
             closing(sqlite3.connect(folder/'survey.sqlite')) as db:
            db.execute('create table progress(c int primary key,x int,y int)')
            def step(x):
                print(json.dumps(x),file=p.stdin,flush=True)
                return json.loads(p.stdout.readline())
            assert step([card,['P','J',wire]])=='ready'
            for t in range(7):
                scene=((PANELS[first if t<3 else second],) if t>=2 else ())
                sensor[t]=(t,now,measure(now,scene))
                if t==2:
                    evidence=sensor[2]
                elif t==3 and mode!='lost' and arm!='one-shot':
                    evidence=sensor[3 if mode=='fresh' else 2]
                else:
                    evidence=None
                if evidence:obs.append(evidence)
                q=tuple(step([t,now,evidence]))
                if t==0:assert q in (HOME,WAY) # installed prefix certificate
                if t==6:
                    assert q==now
                    break
                if q!=now:
                    settled_scene=(PANELS[first if t<3 else second],) if t+1>=2 else ()
                    lawful=q in w.base[now] and not w.block(now,q,w.walls+settled_scene,w.R)
                    if arm=='one-shot' and not lawful:
                        ledger.append(('guard-refused',t+1,q))
                        break
                    assert lawful
                    ledger.append((t+1,q))
                    with db:db.execute('insert into progress values(?,?,?)',(t+1,*q))
                now=q
            p.stdin.close();assert p.wait(timeout=5)==0;p.stdout.close()
            assert [tuple(row) for row in db.execute('select c,x,y from progress order by c')]==[(r[0],*r[1]) for r in ledger if len(r)==2]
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

def main():
    from itertools import product
    card=json.loads(Path(sys.argv[2]).read_text())
    rows=(*product((0,1),(0,1),('fresh','lost','stale'),('success','reply-lost')),)
    for i,(f,s,cue,reply) in enumerate(rows):
        with TemporaryDirectory() as d:
            runs={}
            for arm in ('checked','direct','actual-cops'):
                q=Path(d)/arm;q.mkdir()
                runs[arm]=replay(q,card,(True,False,reply,f,s,cue,True),arm)
            a,b,c=map(runs.get,('checked','direct','actual-cops'))
            assert a==b and a[:7]==c[:7] and a[-1][0]==c[-1][0]
            assert a[-1][0]==(cue=='fresh') and bool(a[-2][2])==(cue=='fresh')
            assert a[-1][1][0:2]==((1,tuple(card['way'])),(2,(1,4)))
            assert all(cut!=3 for cut,_ in a[-1][1])
            assert a[0][1] and a[1]==(reply=='success')
        print(json.dumps(dict(i=i,first=f,current=s,cue=cue,left_reply=reply,
               moves=a[-1][1],local=a[-1][0],second_report=a[-2][2],
               old_gate_released=a[1])),flush=True)
    assert len(rows)==24
    for f,s in ((0,1),(1,0)):
        with TemporaryDirectory() as d:
            a=replay(Path(d),card,(True,False,'success',f,s,'fresh',True),'one-shot')
            assert not a[-1][0] and a[0][1] and a[1]
            assert a[-1][1][-1][0]=='guard-refused'
            print(json.dumps(dict(control='original retained reading',old=f,current=s,
                                  local=False,refusal=a[-1][1][-1])))
if __name__=='__main__':main()
