"""Run in a fresh directory; only standard-library dependencies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,sqlite3,subprocess,sys
from timed import fixtures,named,full,overlap,repair,cube
from collections import Counter
from itertools import combinations

def policy_view(db):
    rows=dict(db.execute('SELECT k, value FROM fact'))
    selected={k:tuple(json.loads(v)) for k,v in db.execute('SELECT k,p FROM pending')}
    return rows,selected

def worker(file,op,phase,arg=''):
    db=sqlite3.connect(file,isolation_level=None)
    db.execute('PRAGMA synchronous=FULL')
    if op=='init':
        db.executescript("""
        PRAGMA journal_mode=WAL;
        CREATE TABLE fact(k TEXT PRIMARY KEY,value TEXT NOT NULL);
        CREATE TABLE pending(k TEXT PRIMARY KEY,p TEXT NOT NULL);
        CREATE TABLE installed(k TEXT PRIMARY KEY,p TEXT NOT NULL);
        CREATE TABLE receipt(k TEXT PRIMARY KEY,p TEXT NOT NULL);
        INSERT INTO fact VALUES('law','shared'),('bridge','none');
        """)
        for k,p in full(fixtures(),named('shared')).items():
            db.execute('INSERT INTO pending VALUES (?,?)',(k,json.dumps(p)))
        q=dict(db.execute('SELECT k,p FROM pending'))['Q']
        db.execute("INSERT INTO installed VALUES ('Q',?)",(q,))
        db.execute("INSERT INTO receipt VALUES ('Q',?)",(q,))
        return 'ready'
    db.execute('BEGIN IMMEDIATE')
    obs,prior=policy_view(db)
    if op=='amend':
        db.execute("UPDATE fact SET value='split' WHERE k='law'")
        # The amendment invalidates only the clock relation, not either
        # local reservation timestamp or U's same-bay later reservation.
        ans='changed-law'
    elif op=='bridge':
        assert arg in ('before','after')
        db.execute("UPDATE fact SET value=? WHERE k='bridge'",(arg,))
        ans='qualified-comparison'
    else:
        assert op in ('Q','I','U')
        prior_receipt=db.execute('SELECT p FROM receipt WHERE k=?',(op,)).fetchone()
        if prior_receipt:
            ans=['historical',json.loads(prior_receipt[0])]
        else:
            choices=fixtures()
            support=named(obs['law'])
            # A separate ideal clock comparison adapter already provided an
            # authorized, current sign. An unqualified sign is just absent.
            if obs['bridge']!='none':
                support=[w for w in support if
                         (w['new']>=w['old'])==(obs['bridge']=='after')]
            assert support
            committed={k:tuple(json.loads(v)) for k,v in db.execute('SELECT k,p FROM installed')}
            C,chosen=repair(choices,choices,named('shared'),support,prior,committed)
            assert chosen is not None
            picked=chosen[op]
            if chosen[op]!=prior[op]:
                db.execute('UPDATE pending SET p=? WHERE k=?',(json.dumps(picked),op))
            db.execute('INSERT INTO installed VALUES (?,?)',(op,json.dumps(picked)))
            db.execute('INSERT INTO receipt VALUES (?,?)',(op,json.dumps(picked)))
            ans=['fresh',picked,sorted(C)]
    if phase=='before':os._exit(61)
    db.commit()
    if phase=='after':os._exit(62)
    return ans

def replay(world,mode,phase):
    with TemporaryDirectory() as d:
        file=Path(d)/'warehouse'
        def call(op,t='reply',arg=''):
            p=subprocess.run([sys.executable,'-B',__file__,'worker',str(file),op,t,arg],
                             capture_output=True,text=True)
            assert p.returncode=={'reply':0,'before':61,'after':62}[t],p
            assert not p.stderr,p
            return json.loads(p.stdout) if t=='reply' else None
        assert call('init')=='ready'
        if mode!='shared': assert call('amend')=='changed-law'
        verdict='after' if world['new']>=world['old'] else 'before'
        if mode=='bridge':assert call('bridge',arg=verdict)=='qualified-comparison'
        # U can commit first, on the same nominal bay. Its planned action
        # survives because there is no overlap in any admissible history.
        u=call('U')
        assert u[:2]==['fresh',['bay',6,1,'aux']] and 'U' not in u[2]
        got=call('I',phase)
        if phase=='before':got=call('I')
        if phase=='after':got=call('I')
        assert len(got)>=2 and got[0]==('historical' if phase=='after' else 'fresh')
        if got[0]=='fresh':
            assert set(got[2])==({'Q','I'} if mode=='split' or mode=='bridge' and verdict=='before' else set())
        bay='bay' if mode=='shared' or mode=='bridge' and verdict=='after' else 'spill'
        assert got[1][0]==bay
        assert call('I')==['historical',got[1]]
        assert call('Q')==['historical',['bay',0,2,'old']]
        with sqlite3.connect(file) as db:
            a,b=[dict(db.execute(f'SELECT * FROM {t}')) for t in ('installed','receipt')]
            assert a==b and set(a)=={'I','Q','U'}
            assert all(not overlap(p,q,world) for p,q in combinations(map(json.loads,a.values()),2))
        return bay

if __name__=='__main__':
    if len(sys.argv)>1:
        _,_,file,op,phase,arg=sys.argv
        print(json.dumps(worker(file,op,phase,arg)))
    else:
        records=Counter()
        risky=0
        for world in cube(range(3),range(3),range(3)):
            a=fixtures()
            risky+=overlap(a['Q'][0],a['I'][0],world)
            # The calendar always reports the same local intervals.
            for mode in ('split','bridge','shared'):
                if mode=='shared' and world['old']!=world['new']: continue
                for phase in ('before','after','reply'):
                    records[(mode,replay(world,mode,phase))]+=1
        assert risky==9
        expected={('bridge','bay'):54,('bridge','spill'):27,
                  ('shared','bay'):27,('split','spill'):81}
        assert dict(records)==expected
        print(sorted((k,b,v) for (k,b),v in records.items()))
        print('blind shared-clock continuation would conflict in',risky,'of 27 split worlds')
