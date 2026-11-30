"""Install a source-enforced effective-time promise through the native callback."""
import json,sqlite3
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from contextlib import closing
from scope_writer import install,key
from reveal_source_cut import replay,gate_setup,snapshot
from clock_law import source,fit,earliest_after
from qualify_effect import observers
from consumer_port import installed_contract
from live_replay import worker
import effective as E

def trial(root,truth,exact,g,portal,phase,mode,release_delta,proof,notice):
    cutoff=portal["hulls"][1][1]
    end=cutoff+65_005+release_delta
    db=root/"effect.sqlite"
    before=gate_setup(db,portal)
    def echo(rs):
        with sqlite3.connect(db) as c:c.executemany("INSERT INTO Echo VALUES (?,?,?)",rs)
    at,stamp=source(mode,phase,cutoff,echo)
    reference=[truth[g,p,"wide","effect","after"] for p in (0,1)]
    candidate=[truth[g,p,mode,"bounded","after"] for p in (0,1)]
    scores=[(observers(r,cutoff+75_000),observers(t,cutoff+75_000)) for r,t in zip(reference,candidate)]
    weights=((1,3),(3,1))
    def vector(field):
        return [sum(w for w,(a,b) in zip(q,scores) if a[field]!=b[field]) for q in weights]
    old,timing=vector("on-time gate service"),vector("continued effect and timing")
    holds=tuple(sorted(map(tuple,portal["hulls"])))
    bank={}
    for row in candidate:
        k=row.request,holds,row.visible
        bank[key(*k)]=(int("old exact receipt" in exact[k]),json.dumps(old),json.dumps(timing))
    with sqlite3.connect(db) as c:
        install(c,((k,*v) for k,v in bank.items()))
        E.install(c)
    assert worker(db,0,"apply","M",before,"effect","reply")=="closed"
    issuer=root/"independent-issuer.sqlite"
    proposed=at-200_000
    with closing(sqlite3.connect(issuer,isolation_level=None)) as c:
        E.issuer_start(c,end)
        active=E.issue(c,proposed) if notice!="none" else None
    with Popen(["../radio/effective_transport",proof,notice,str(at)],stdin=PIPE,stdout=PIPE,
               stderr=PIPE,text=True) as r:
        g1,r1,tx,rx,side=map(int,r.stdout.readline().split())
        assert (g1,r1)==(proof=="delivered",notice=="early")
        assert (tx,rx,side)==(2*((proof!="withheld")+(notice in ("early","lost"))),2*(g1+r1),1)
        if g1:
            with sqlite3.connect(db) as c:
                assert not E.observe_token(c,"unregistered","G1","Q",end)
                assert not E.observe_token(c,"P","G1","other",end)
                assert E.observe_token(c,"P","G1","Q",end)
        cmd=("apply","Q",at,"bounded")
        echo_rows=tuple(snapshot(db,"SELECT s,g,r FROM Echo ORDER BY s"))
        fit0=fit(echo_rows)
        possible=range(stamp-fit0.high,stamp-fit0.low+1)
        # Exact same-observation oracle, not evaluator-side knowledge that
        # the actual issue happened to be late or absent in this run.
        # Silence cannot rule out a stricter version. A qualified promise
        # instead rules out its effectiveness throughout the cut cell.
        oracle=max(timing)<=2 or (bool(g1) and all(t<end for t in possible))
        if oracle:
            assert worker(db,52,*cmd,"after",stamp)==""
        else:
            assert worker(db,0,*cmd,"reply",stamp)=="risk-refused"
        hist=snapshot(db,"SELECT * FROM RiskHistory")
        assert len(hist)==oracle
        r.stdin.write("c\n");r.stdin.flush()
        g2,r2,tx2,rx2,side2=map(int,r.stdout.readline().split())
        assert r.wait(timeout=8)==0 and not r.stderr.read()
        assert (g2,r2,tx2,rx2,side2)==(g1,notice in ("early","late"),
              2*((proof!="withheld")+(notice!="none")),2*(g1+(notice in ("early","late"))),1)
    # Audit independently against the actual authorized issuer timestamp.
    assert active is None or active>=end
    assert snapshot(issuer,"SELECT request_cut,active_cut FROM Issued") == ([] if active is None else [(proposed,active)])
    if phase==1 and release_delta==-15_000 and active is not None:
        assert active==at
        if mode=="narrow":assert not oracle
    assert not (oracle and active is not None and active<=at and max(timing)>2)
    if oracle:
        got=worker(db,0,*cmd,"reply",stamp)
        row=candidate[phase]
        assert got==row.original[2]
        if got=="blocked":
            wait=earliest_after(cutoff,stamp,fit0)
            assert worker(db,43,"issue","Q2",before+2_000_000,250_000)==""
            assert worker(db,0,"apply","Q2",at+wait,"bounded","reply",stamp+wait)=="closed"
        assert snapshot(db,"SELECT key,start,finish FROM Installed ORDER BY key")==list(row.installed)
    else:
        assert snapshot(db,"SELECT key FROM Receipt")==[("M",)]
    assert snapshot(db,"SELECT key FROM Receipt WHERE key='M'")==[("M",)]
    return oracle,active is not None and active>proposed,max(timing)<=2

def main():
    truth=replay()
    portals={g["gate"]:g for g in map(json.loads,Path("PORTAL.jsonl").read_text().splitlines())}
    exact=installed_contract(truth,portals)
    results={}
    with TemporaryDirectory() as t:
        for i,key0 in enumerate(product(portals,(0,1),("narrow","cumulative"),
              (-15000,0,1),("delivered","withheld","lost"),("none","early","late","lost"))):
            g,*args=key0
            p=Path(t)/str(i);p.mkdir()
            results[key0]=trial(p,truth,exact,g,portals[g],*args)
    for (g,phase,mode,delta,proof,notice),(pay,deferred,robust) in results.items():
        assert robust==(mode=="cumulative")
        assert pay==(robust or proof=="delivered" and (phase==0 or delta==1))
        assert deferred==(notice!="none")
    print(json.dumps(dict(cases=len(results),admitted=sum(v[0] for v in results.values()),
      match_safe_without_proof=sum(v[2] for v in results.values()),
      additional_with_qualified_hold=sum(v[0] and not v[2] for v in results.values()),
      issuer_changes_delayed=sum(v[1] for v in results.values()),
      original_and_separate_service_preserved=len(results)),sort_keys=True))
if __name__=="__main__":main()
