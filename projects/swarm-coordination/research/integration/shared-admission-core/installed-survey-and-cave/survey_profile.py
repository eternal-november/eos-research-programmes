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
from installation import installed,hashes
def replay(folder,card,case,arm,permit_loss=False):
    HOME,WAY,GOAL,PANELS,_,_=configure(w,BASE,card)
    def measure(pos,scene):
        return reads(w,PANELS,pos,scene)
    a,b,reply,first,second,mode,late=case
    def during(r,route):
        wire=old.radio_send(r,'9.625','P','J','570c01040103',permit_loss)
        assert route('read')[0]==1
        with installed(folder/'common-rover','survey','J') as j:
            ack=j('scope','P','J',wire,'77/8')
            ready=j('start','local','J',None,'77/8')
            assert (ready=='enter')==(ack=='scope')==(wire is not None)
            assert j('start','local','J',None,'77/8') is None
        local_wire=wire if ready else None
        now=HOME; ledger=[]; sensor={}; obs=[]
        with Popen([sys.executable,'-I',str(HERE/'actor.py'),str(BASE),arm],cwd=folder,
                   stdin=PIPE,stdout=PIPE,text=True) as p,\
             closing(sqlite3.connect(folder/'survey.sqlite')) as db:
            db.execute('create table progress(c int primary key,x int,y int)')
            def step(x):
                print(json.dumps(x),file=p.stdin,flush=True)
                return json.loads(p.stdout.readline())
            assert step([card,['P','J',local_wire]])=='ready'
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
        with installed(folder/'common-receiver','survey','P') as f:
            settled=f('settlement','J','P',packet,'95/8')
            assert settled==packet
        return opened,tuple(route('read')),settled
    rec=old.trial(folder,a,b,reply,'separate','checked' if arm=='checked' else 'direct',settle,during)
    assert rec[0][1] and rec[0][0]==rec[1]==(reply=='success')
    return rec

def main():
    from itertools import product
    casefiles=('public-known.json','public-changed.json')
    for filename,f,cue,late,permit,left in (
            ('public-known.json',0,'fresh',True,True,'success'),
            ('public-known.json',1,'stale',True,True,'reply-lost'),
            ('public-changed.json',1,'fresh',True,True,'success'),
            ('public-changed.json',0,'fresh',False,True,'success'),
            ('public-changed.json',0,'fresh',True,False,'reply-lost')):
        card=json.loads((HERE/filename).read_text())
        reports=[]
        for arm in ('checked','direct','actual-cops'):
            with TemporaryDirectory() as d:
                folder=Path(d)
                q=replay(folder,card,(True,False,left,f,1-f,cue,late),arm,not permit)
                facts={}
                for role,path in (('J','common-rover'),('P','common-receiver')):
                    with installed(folder/path,'survey',role) as p:facts[role]=p('audit')
                assert q[-1][0]==(cue=='fresh' and permit)
                assert bool(q[-2][2])==(q[-1][0] and late)
                reports.append(dict(arm=arm,old_gate_released=q[1],right_separate=q[0][1],
                    actual_survey=q[-1][0],motion=q[-1][1],new_report=q[-2][2],stored=facts))
        print(json.dumps(dict(card=filename,first=f,cue=cue,contact=late,permission=permit,
                    installation=hashes(),arms=reports),sort_keys=True))
if __name__=='__main__':main()
