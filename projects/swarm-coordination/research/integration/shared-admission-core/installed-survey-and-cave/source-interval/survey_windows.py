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
from scope_source import plant
def replay(folder,card,case,arm,window,permit_loss=False):
    HOME,WAY,GOAL,PANELS,_,_=configure(w,BASE,card)
    def measure(pos,scene):
        return reads(w,PANELS,pos,scene)
    a,b,reply,second,mode,late=case
    first=1-second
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
        with Popen([sys.executable,'-I',str(HERE/'actor.py'),str(BASE),'checked' if arm=='unguarded' else arm],cwd=folder,
                   stdin=PIPE,stdout=PIPE,text=True) as p,\
             closing(sqlite3.connect(folder/'survey.sqlite')) as db,\
             plant(folder/'panel-source',first,Q('15/4') if window=='blocked' else Q('25/4')) as physical:
            db.execute('create table progress(c int primary key,x int,y int)')
            def step(x):
                print(json.dumps(x),file=p.stdin,flush=True)
                return json.loads(p.stdout.readline())
            assert step([card,['P','J',local_wire]])=='ready'
            for t in range(7):
                # Earlier panel change exactly as in the successive survey.
                if t==3:
                    assert physical('replace',3,second)=='put'
                version=physical('read',t)
                scene=(PANELS[version],) if t>=2 else ()
                sensor[t]=(t,now,measure(now,scene))
                evidence=None
                if t==2:evidence=sensor[2]
                if t==3 and mode=='fresh':
                    if window!='none':
                        end=4 if window=='first-only' else 6
                        actual,held=physical('lease',3,end)
                        assert actual==version
                    else:held=None
                    # A truthful raw reading without a source-enforced
                    # interval does not license the remaining effects.
                    if held=='6' or arm=='unguarded':evidence=sensor[3]
                if t==3:
                    request=physical('replace',Q(7,2),first)
                    expected='defer' if (mode=='fresh' and window in ('full','first-only')) else 'put'
                    assert request==expected
                if evidence:obs.append(evidence)
                q=tuple(step([t,now,evidence]))
                if t==0:assert q in (HOME,WAY) # installed prefix certificate
                if t==6:
                    assert q==now
                    break
                if q!=now:
                    settled_scene=(PANELS[physical("read",t+1)],) if t+1>=2 else ()
                    lawful=q in w.base[now] and not w.block(now,q,w.walls+settled_scene,w.R)
                    if arm=='unguarded' and not lawful:
                        ledger.append(('guard-refused',t+1,q))
                        break
                    assert lawful
                    ledger.append((t+1,q))
                    with db:db.execute('insert into progress values(?,?,?)',(t+1,*q))
                now=q
            p.stdin.close();assert p.wait(timeout=5)==0;p.stdout.close()
            assert [tuple(row) for row in db.execute('select c,x,y from progress order by c')]==[(r[0],*r[1]) for r in ledger if len(r)==2]
            after=physical('read',Q(49,8))
            assert after==first # queued obligation eventually executes
            trace=tuple(map(tuple,physical('audit')))
        return now==GOAL,tuple(ledger),tuple(obs),trace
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
    for name,w,second,left in product(('public-known.json','public-changed.json'),
                 ('full','first-only','none','blocked'),(0,1),('success','reply-lost')):
        card=json.loads((HERE/name).read_text())
        outcomes=[]
        for arm in ('checked','direct','actual-cops'):
            with TemporaryDirectory() as td:
                q=replay(Path(td),card,(True,False,left,second,'fresh',True),arm,w)
                assert q[-1][0]==(w=='full') and bool(q[-2][2])==(w=='full') and q[0][1]
                assert q[1]==(left=='success')
                outcomes.append(q)
        a,b,c=outcomes
        assert a==b and a[:7]==c[:7] and a[-1][0]==c[-1][0]
        print(json.dumps(dict(card=name,window=w,panel=second,left=left,local=a[-1][0],
               report=a[-2][2],authority=a[-1][-1])),flush=True)
    for w in ('none','first-only'):
        with TemporaryDirectory() as td:
            card=json.loads((HERE/'public-known.json').read_text())
            a=replay(Path(td),card,(True,False,'success',0,'fresh',True),'unguarded',w)
            assert not a[-1][0] and not a[-2][2] and a[1] and a[0][1]
            assert a[-1][1][-1][0]=='guard-refused'
        print(json.dumps(dict(control=w,rejected=a[-1][1][-1],old_work=a[1])),flush=True)
if __name__=='__main__':main()
