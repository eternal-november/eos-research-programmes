"""Use actual broker callbacks to qualify a separately issued amendment."""
import json,sqlite3,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from itertools import product
from scope_writer import install,key
from reveal_source_cut import replay,gate_setup,snapshot
from clock_law import source,fit,earliest_after
from qualify_effect import observers
from consumer_port import installed_contract
from live_replay import worker

def trial(tmp,truth,exact,g,portal,phase,mode,delivery,policy):
    root=Path(tmp)
    cutoff=portal['hulls'][1][1]
    db=root/'effect.sqlite'
    before=gate_setup(db,portal)
    def echo(rs):
        with sqlite3.connect(db) as c:c.executemany('INSERT INTO Echo VALUES (?,?,?)',rs)
    at,stamp=source(mode,phase,cutoff,echo)
    reference=[truth[g,p,'wide','effect','after'] for p in (0,1)]
    candidate=[truth[g,p,mode,'bounded','after'] for p in (0,1)]
    scores=[(observers(r,cutoff+75_000),observers(t,cutoff+75_000)) for r,t in zip(reference,candidate)]
    laws=((1,3),(3,1))
    def vector(field):
        return [sum(w for w,(a,b) in zip(q,scores) if a[field]!=b[field]) for q in laws]
    a,b=vector('on-time gate service'),vector('continued effect and timing')
    holds=tuple(sorted(map(tuple,portal['hulls'])))
    bank={}
    for row in candidate:
        local=(row.request,holds,row.visible)
        bank[key(*local)]=(int('old exact receipt' in exact[local]),json.dumps(a),json.dumps(b))
    with sqlite3.connect(db) as conn:install(conn,((k,*v) for k,v in bank.items()))
    assert worker(db,0,'apply','M',before,'effect','reply')=='closed'
    # This SQLite log belongs to the independent issuer; writer never opens it.
    with sqlite3.connect(root/'authority.sqlite') as auth:
        auth.execute('CREATE TABLE Issued(name TEXT PRIMARY KEY,at INTEGER NOT NULL)')
        if delivery!='none':
            auth.execute('INSERT INTO Issued VALUES (?,?)',('R1',at-200_000))
    request,=snapshot(db,"SELECT key,nominal,span FROM Pending WHERE key='Q'")
    occupied=tuple(snapshot(db,'SELECT start,finish FROM Hold ORDER BY start,finish'))
    echoes=tuple(snapshot(db,'SELECT s,g,r FROM Echo ORDER BY s'))
    local_key=key(request,occupied,(stamp,echoes))
    with Popen(['../radio/transport',delivery,str(at)],stdin=PIPE,stdout=PIPE,
               stderr=PIPE,text=True) as rf:
        before_recv,tx,rx,side=rf.stdout.readline().split()
        assert (int(tx),int(rx),int(side))==({'none':0,'early':2,'late':0,'lost':2}[delivery],
                                            2*int(delivery=='early'),1)
        if before_recv=='R1':
            assert worker(db,0,'amend','safety-office','binding')=='no-inherited-Q'
        else:assert before_recv=='-'
        # The only inputs at decision: observed request/holds/clock evidence,
        # registered certificate vector, and actually received scope.
        # Broker charge, queued message and issuer record are not inputs.
        with sqlite3.connect(db) as c:
            sc,=c.execute('SELECT epoch FROM Scope ORDER BY epoch DESC LIMIT 1').fetchone()
            bound=json.loads(c.execute('SELECT timing FROM Forecast WHERE key=?',(local_key,)).fetchone()[0])
        # Baseline policy consumes receipt only. Robust alternative cares
        # about a possible issue irrespective of receipt.
        allowed=(policy!='robust' or max(bound)<=2)
        args=('apply','Q',at,'bounded')
        committed=False
        if allowed and (sc==0 or max(bound)<=2):
            assert worker(db,52,*args,'after',stamp)==''
            committed=True
        elif allowed:
            assert worker(db,0,*args,'reply',stamp)=='risk-refused'
        history=snapshot(db,'SELECT * FROM RiskHistory')
        assert len(history)==committed
        rf.stdin.write('c\n');rf.stdin.flush()
        after_recv,tx2,rx2,side2=rf.stdout.readline().split()
        assert rf.wait(timeout=8)==0 and not rf.stderr.read()
        assert int(side2)==1
        assert int(tx2)==2*int(delivery!='none') and int(rx2)==2*int(delivery in ('early','late'))
        if after_recv=='R1' and before_recv=='-':
            report=worker(db,0,'amend','safety-office','binding')
            assert report==('no-inherited-Q' if not committed else
               ('inherited-pass' if max(bound)<=2 else 'inherited-violation'))
        else:assert after_recv==before_recv
    if committed:
        row=candidate[phase]
        got=worker(db,0,*args,'reply',stamp)
        assert got==row.original[2]
        if got=='blocked':
            wait=earliest_after(cutoff,stamp,fit(snapshot(db,'SELECT s,g,r FROM Echo')))
            assert worker(db,43,'issue','Q2',before+2_000_000,250_000)==''
            assert worker(db,0,'apply','Q2',at+wait,'bounded','reply',stamp+wait)=='closed'
        assert snapshot(db,'SELECT key,start,finish FROM Installed ORDER BY key')==list(row.installed)
    else:
        assert snapshot(db,'SELECT key FROM Receipt')==[('M',)]
        assert snapshot(db,'SELECT key FROM Installed')==[('M',)]
    # Scoring authority checks true issue independently of local state.
    issued=bool(snapshot(root/'authority.sqlite','SELECT * FROM Issued'))
    issuer_ok=not(committed and issued and max(b)>2)
    receipt_ok=not(committed and before_recv=='R1' and max(b)>2)
    local=(local_key,sc,before_recv,tuple(bound))
    # Direct comparator uses the same raw cutoff data and exact robust cap.
    reference_admit=(max(b)<=2 or (before_recv=='-' and policy!='robust'))
    assert committed==reference_admit
    return local,committed,issuer_ok,receipt_ok

def main():
    truth=replay()
    portals={g['gate']:g for g in map(json.loads,Path('PORTAL.jsonl').read_text().splitlines())}
    exact=installed_contract(truth,portals)
    sums={}
    with TemporaryDirectory() as tmp:
        for i,(g,phase,mode,transport,policy) in enumerate(product(portals,(0,1),('narrow','cumulative'),
                ('none','early','late','lost'),('receipt','robust'))):
            path=Path(tmp)/str(i);path.mkdir()
            sums[g,phase,mode,transport,policy]=trial(path,truth,exact,g,portals[g],phase,mode,transport,policy)
    for g,ph in product(portals,(0,1)):
        k=g,ph,'narrow'
        none=sums[*k,'none','receipt']
        lost=sums[*k,'lost','receipt']
        late=sums[*k,'late','receipt']
        assert none[0]==lost[0]==late[0]
        assert none[1:]==(True,True,True)
        assert lost[1:]==late[1:]==(True,False,True)
        assert all(sums[*k,b,'robust'][1:]==(False,True,True) for b in ('none','early','late','lost'))
        assert all(sums[g,ph,'cumulative',b,p][1:]==(True,True,True)
            for b,p in product(('none','early','late','lost'),('receipt','robust')))
    print(json.dumps(dict(cases=len(sums),issuer_effective_violations=sum(not r[2] for r in sums.values()),
      prospective_receipt_effective_violations=sum(not r[3] for r in sums.values()),paired_equal_transcripts=sum(2 for g,ph in product(portals,(0,1))))))
if __name__=='__main__':main()
