"""Pins #1102 as source/comparator; runs the cut check in the actual worker transaction."""
import json,sys,sqlite3
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from itertools import product
from scope_writer import install,key
from reveal_source_cut import replay,gate_setup,snapshot
from clock_law import source,fit,earliest_after
from qualify_effect import observers
from consumer_port import installed_contract

def worker(db,status,*args):
    p=run([sys.executable,'worker_scoped.py',str(db),*map(str,args)],capture_output=True,text=True,timeout=10)
    assert p.returncode==status and not p.stderr,p
    return p.stdout.strip()

def main():
    truth=replay()
    gates={g['gate']:g for g in map(json.loads,Path('PORTAL.jsonl').read_text().splitlines())}
    exact=installed_contract(truth,gates)
    laws=((1,3),(3,1))  # numerator over four; ex ante, no phase lookup in writer
    count={}
    with TemporaryDirectory() as tmp:
        for i,(g,ph,mode,death,revision,when) in enumerate(product(gates,(0,1),
                ('wide','narrow','cumulative'),('before','after'),
                ('prospective','binding'),('early','late'))):
            portal=gates[g]; hulls=tuple(sorted(map(tuple,portal['hulls'])))
            stop=portal['hulls'][1][1]; deadline=stop+75_000
            db=Path(tmp)/str(i)
            baseline=tuple(truth[g,p,'wide','effect',death] for p in (0,1))
            plan=tuple(truth[g,p,mode,'bounded',death] for p in (0,1))
            pairs=[(observers(r,deadline),observers(c,deadline)) for r,c in zip(baseline,plan)]
            def certificate(field):
                return [sum(w for w,(r,c) in zip(law,pairs) if r[field]!=c[field]) for law in laws]
            old,timing=certificate('on-time gate service'),certificate('continued effect and timing')
            bank={}
            for row in plan:
                k=(row.request,hulls,row.visible)
                bank[key(*k)]=(int('old exact receipt' in exact[k]),json.dumps(old),json.dumps(timing))
            start=gate_setup(db,portal)
            with sqlite3.connect(db) as c:install(c,((k,*v) for k,v in bank.items()))
            def echoes(rs):
                with sqlite3.connect(db) as c:c.executemany("INSERT INTO Echo VALUES (?,?,?)",rs)
            at,stamp=source(mode,ph,stop,echoes)
            assert worker(db,0,'apply','M',start,'effect','reply')=='closed'
            assert worker(db,0,'amend','unauthorized',revision)=='not-qualified'
            assert snapshot(db,'SELECT count(*) FROM Scope')==[(1,)]
            if when=='early':
                assert worker(db,0,'amend','safety-office',revision)=='no-inherited-Q'
            args=('apply','Q',at,'bounded')
            # Independent source-oracle verdict checks all histories with this view, and the same indexed masses.
            hard=all(baseline[j].original==plan[j].original for j in (0,1) if plan[j].visible==plan[ph].visible)
            should=hard and (when=='late' or all(sum(w for w,(r,c) in zip(law,pairs)
                if r['continued effect and timing']!=c['continued effect and timing'])<=2 for law in laws))
            if not should:
                assert worker(db,0,*args,'reply',stamp)==('risk-refused' if hard else 'hard-refused')
                assert snapshot(db,'SELECT key FROM Receipt')==[('M',)]
                assert snapshot(db,'SELECT count(*) FROM RiskHistory')==[(0,)]
                assert snapshot(db,"SELECT key FROM Pending WHERE key='Q'")==[('Q',)]
                branch='risk-refused' if hard else 'hard-refused'
            else:
                assert worker(db,51 if death=='before' else 52,*args,death,stamp)==''
                assert snapshot(db,'SELECT count(*) FROM RiskHistory')==[(int(death=='after'),)]
                if when=='late' and death=='after':
                    branch=worker(db,0,'amend','safety-office',revision)
                elif when=='late':
                    # The crash lost the would-be grant: receipt before retry binds.
                    branch=worker(db,0,'amend','safety-office',revision)
                else: branch='early-pass'
                if when=='late' and death=='before' and mode=='narrow':
                    assert branch=='no-inherited-Q'
                    assert worker(db,0,*args,'reply',stamp)=='risk-refused'
                    assert snapshot(db,'SELECT count(*) FROM RiskHistory')==[(0,)]
                    assert snapshot(db,'SELECT key FROM Receipt')==[('M',)]
                    branch='late-before-commit-refused'
                else:
                    expected=plan[ph]
                    got=worker(db,0,*args,'reply',stamp)
                    assert got==expected.original[2]
                    assert snapshot(db,"SELECT key,at,decision FROM Receipt WHERE key='Q'")==[expected.original]
                    if got=='blocked':
                        wait=earliest_after(stop,stamp,fit(snapshot(db,'SELECT s,g,r FROM Echo')))
                        assert worker(db,43,'issue','Q2',start+2_000_000,250_000)==''
                        assert worker(db,0,'apply','Q2',at+wait,'bounded','reply',stamp+wait)=='closed'
                        assert snapshot(db,"SELECT key,at,decision FROM Receipt WHERE key='Q2'")==[expected.retry]
                    assert snapshot(db,'SELECT key,start,finish FROM Installed ORDER BY key')==list(expected.installed)
                    assert snapshot(db,'SELECT count(*) FROM RiskHistory')==[(1,)]
                    assert snapshot(db,'SELECT original_ok FROM RiskHistory')==[(1,)]
                    if when=='late' and death=='after':
                        assert branch==('prior-Q-exempt' if revision=='prospective' else
                            ('inherited-violation' if mode=='narrow' else 'inherited-pass'))
                    if when=='late' and death=='before':
                        assert branch=='no-inherited-Q'
            assert snapshot(db,"SELECT key FROM Installed WHERE key='M'")==[('M',)]
            count[branch]=count.get(branch,0)+1
    assert sum(count.values())==96
    assert count=={'hard-refused':32,'risk-refused':16,'late-before-commit-refused':8,
        'prior-Q-exempt':8,'inherited-violation':4,'inherited-pass':4,'early-pass':16,'no-inherited-Q':8},count
    print(json.dumps(count,sort_keys=True))
if __name__=='__main__':main()
