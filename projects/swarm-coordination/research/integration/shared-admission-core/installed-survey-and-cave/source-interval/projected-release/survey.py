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
from projection import source, path_edges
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
        with Popen([sys.executable,'-I',str(HERE/'actor.py'),str(BASE),'checked' if arm=='blanket' else arm],cwd=folder,
                   stdin=PIPE,stdout=PIPE,text=True) as p,\
             closing(sqlite3.connect(folder/'survey.sqlite')) as db:
            db.execute('create table progress(c int primary key,x int,y int)')
            def step(x):
                print(json.dumps(x),file=p.stdin,flush=True)
                return json.loads(p.stdout.readline())
            assert step([card,['P','J',local_wire]])=='ready'
            claim=old_source=None
            actual=second
            for t in range(7):
                scene=(PANELS[first if t==2 else second],) if t>=2 else ()
                sensor[t]=(t,now,measure(now,scene))
                arc=lambda e:json.dumps(e,separators=(',',':'))
                evidence=sensor[t] if t in (2,3) else None
                if t==3:
                    # Same advance law and candidate motion for every arm.
                    # Earlier and later readings are genuine native rays.
                    matches=[j for j,panel in enumerate(PANELS) if measure(now,(panel,))==sensor[t][2]]
                    assert len(matches)==1
                    edges=path_edges(w,now,GOAL,(PANELS[matches[0]],))
                    assert len(edges)==3
                    rel=w.panel(edges[0]) if window!='adverse' else PANELS[first]
                    other=w.panel(edges[1])
                    req={'compatible':Q(9,2),'timed':Q(7,2),'adverse':Q(9,2),'latent':Q(9,2)}
                    deadline=req[window]+Q(1,4) if window!='timed' else Q(17,4)
                    commands={'next':deadline}
                    if window=='latent':commands['alternative']=deadline
                    cat=dict(initial='seen',book=str(req[window]),
                             requests={k:str(v) for k,v in commands.items()},
                             phases={key:[arc(e) for e in sorted(w.E) if not w.block(*e,(panel,),w.R)]
                                     for key,panel in [('seen',PANELS[second]),('next',rel),('alternative',other)]})
                    claimed=[(arc(e),str(4+i)) for i,e in enumerate(edges)]
                    assert cat['phases']['seen']!=cat['phases']['next']
                    keep=source(folder/'projection-source',cat)
                    old_source=keep.__enter__()
                    mode=arm if arm!='actual-cops' else 'checked'
                    claim=old_source('admit',3,mode,claimed)
                    if not claim:evidence=None
                    if req[window]<4:
                        old_source('request',req[window],'next')
                if evidence:obs.append(evidence)
                q=tuple(step([t,now,evidence]))
                if t==6:
                    assert q==now
                    break
                if t>=3 and claim:
                    assert q!=now and w.edge(now,q)==edges[t-3],(q,now,edges)
                    tag=old_source('effect',t+1,arc(w.edge(now,q)))
                    actual=dict(seen=PANELS[second],next=rel,alternative=other)[tag]
                else:
                    if t>=3 and not claim:assert q==now
                    actual=PANELS[first if t+1==2 else second]
                if q!=now:
                    lawful=q in w.base[now] and not w.block(now,q,w.walls+((actual,) if t+1>=2 else ()),w.R)
                    assert lawful
                    ledger.append((t+1,q))
                    with db:db.execute('insert into progress values(?,?,?)',(t+1,*q))
                now=q
                if t==3 and req[window]>4:
                    old_source('request',req[window],'next')
            p.stdin.close();assert p.wait(timeout=5)==0;p.stdout.close()
            assert [tuple(row) for row in db.execute('select c,x,y from progress order by c')]==[(r[0],*r[1]) for r in ledger]
            assert old_source('read',6)=='next'
            trace=old_source('audit',6)
            keep.__exit__(None,None,None)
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
    for name,mode,second,left in product(('public-known.json','public-changed.json'),
                 ('compatible','timed','adverse','latent'),(0,1),('success','reply-lost')):
        card=json.loads((HERE/name).read_text())
        outcomes={}
        for arm in ('checked','direct','actual-cops','blanket'):
            with TemporaryDirectory() as td:
                q=replay(Path(td),card,(True,False,left,second,'fresh',True),arm,mode)
                assert bool(q[-2][2])==q[-1][0]==(mode in ('compatible','timed') and arm!='blanket')
                outcomes[arm]=dict(local=q[-1][0],report=q[-2][2],events=q[-1][-1],preserved=(q[0],q[1]),motion=q[-1][1])
        for a in ('direct','actual-cops'):
            for k in outcomes[a]:
                if k!='events':assert outcomes[a][k]==outcomes['checked'][k]
        print(json.dumps(dict(card=name,mode=mode,second=second,older=left,arms=outcomes)),flush=True)
if __name__=='__main__':main()
