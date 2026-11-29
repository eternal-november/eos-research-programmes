from contextlib import closing
from itertools import product
from json import dumps, loads
from pathlib import Path
import sqlite3, subprocess, sys
from tempfile import TemporaryDirectory
from materialize import materialize,ROOT

def run_arm(dirname):
    sys.path.insert(0,str(dirname))
    from bridge import gate_setup,invoke_gate,portals,start
    from clock_law import source,transported,earliest_after,deny
    result=[]
    for w,gc,phase,calib in product(range(2),('before','after'),range(2),
                    ('simultaneous','skew-bounded','no-bridge')):
        # Unique gate projections of the original native sweep. Radio miss
        # and dock crash do not enter this gate subprocess and are not counted.
        portal=portals[1-w]
        hold=portal['hulls'][1][1]
        active,old=[],[]
        tick,stamp=source('cumulative',phase,hold,active.append)
        source('cumulative',1-phase,hold,old.append)
        with TemporaryDirectory() as t:
            db=Path(t)/'gate.sqlite'
            when=gate_setup(db,portal)
            with closing(start(db)) as g, g:
                g.executemany('INSERT INTO Echo VALUES(?,?,?,?)',
                    ((7,*active[0][0]),(6,*old[0][1])))
                if calib!='no-bridge':
                    d=2*(stamp-tick)
                    g.execute('INSERT INTO ClockBridge VALUES(?,?,?,?)',
                              (6,7,d,d+(120000 if calib=='skew-bounded' else 0)))
                limits=transported(g)
            assert invoke_gate(db,('apply','M',when,'effect','reply'),0)=='closed'
            event=('apply','Q',tick,'bounded')
            assert invoke_gate(db,(*event,gc,stamp),51 if gc=='before' else 52)==''
            q=invoke_gate(db,(*event,'reply',stamp),0)
            wait=0
            if q=='blocked':
                wait=earliest_after(hold,stamp,limits)
                assert wait>0 and not deny(portal['hulls'],250000,stamp+wait,limits)
                assert deny(portal['hulls'],250000,stamp+wait-1,limits)
                assert invoke_gate(db,('issue','Q2',when+2000000,250000),43)==''
                assert invoke_gate(db,('apply','Q2',tick+wait,'bounded','reply',stamp+wait),0)=='closed'
            with closing(start(db)) as g:
                placed=g.execute('SELECT key,start,finish FROM Installed ORDER BY start').fetchall()
                receipts=g.execute('SELECT key,at,decision FROM Receipt ORDER BY key').fetchall()
                events=g.execute('SELECT key,at,decision FROM Event ORDER BY key').fetchall()
            assert receipts==events and len(placed)==2 and placed[0][0]=='M'
            assert not any(max(a,c)<=min(b,d) for _,a,b in placed for c,d in portal['hulls'])
            result.append([w,gc,phase,calib,limits,q,wait,placed,receipts,
                           placed[-1][1]<=hold+75000])
    print(dumps(result,separators=(',',':')))

def observer_debt(dirname):
    sys.path.insert(0,str(dirname))
    from bridge import gate_setup,portals,start,invoke_gate
    from observer_kernel import transported,UnqualifiedContext
    with TemporaryDirectory() as t:
        db=Path(t)/'gate.sqlite'
        when=gate_setup(db,portals[0])
        with closing(start(db)) as g:
            g.execute('BEGIN')
            g.execute('INSERT INTO Echo VALUES (7,100,104,108)')
            assert transported(g)==(-4,4)
            g.rollback()
            assert g.execute('SELECT COUNT(*) FROM ObserverAxis').fetchone()==(0,)
            assert g.execute('SELECT COUNT(*) FROM Echo').fetchone()==(0,)
        assert invoke_gate(db,('apply','M',when,'effect','reply'),0)=='closed'
        assert invoke_gate(db,('apply','Q',when+2000000,'bounded','reply',0),54)==''
        with closing(start(db)) as g,g:
            assert g.execute("SELECT key FROM Receipt").fetchall()==[('M',)]
            assert g.execute("SELECT key FROM Installed").fetchall()==[('M',)]
            assert g.execute("SELECT key FROM Pending WHERE key='Q'").fetchone()==('Q',)
            for sql in ['INSERT INTO Echo VALUES (5,100,104,108)',
                        'INSERT INTO ClockBridge VALUES (5,7,0,1)']:
                try:g.execute(sql)
                except sqlite3.IntegrityError:pass
                else:raise AssertionError(sql)
            g.execute('INSERT INTO Echo VALUES (7,100,104,108)')
            for sql in ['UPDATE Echo SET era=6','DELETE FROM Echo']:
                try:g.execute(sql)
                except sqlite3.IntegrityError:pass
                else:raise AssertionError(sql)
            once=transported(g)
            g.execute('INSERT INTO Echo VALUES (7,100,104,108)')
            assert transported(g)==once
            g.execute('INSERT INTO ClockBridge VALUES (6,7,0,1)')
            try: transported(g)
            except UnqualifiedContext:pass
            else:raise AssertionError('cannot synthesize the absent old echo')
    print('observer rollback, duplicate, scope, erasure, and exact-debt checks passed')

if __name__=='__main__':
    if len(sys.argv)>1:
        {'arm':run_arm,'debt':observer_debt}[sys.argv[1]](Path(sys.argv[2]))
    else:
        with TemporaryDirectory() as t:
            paths=[Path(t)/x for x in ('direct','consuming')]
            for i,p in enumerate(paths):materialize(p,i)
            cmds=[[sys.executable,__file__,'arm',str(p)] for p in paths]
            ps=[subprocess.Popen(c,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True) for c in cmds]
            out=[p.communicate() for p in ps]
            assert all(p.returncode==0 and not e for p,(_,e) in zip(ps,out)),out
            assert out[0][0]==out[1][0]
            rows=loads(out[0][0])
            for k in ('simultaneous','skew-bounded','no-bridge'):
                part=[x for x in rows if x[3]==k]
                print(k,len(part),sum(x[-1] for x in part))
            assert len(rows)==24
            assert [sum(x[-1] for x in rows if x[3]==k)
                    for k in ('simultaneous','skew-bounded','no-bridge')]==[8,4,4]
            print('24 distinct protected gate records compared')
            subprocess.run([sys.executable,__file__,'debt',str(paths[1])],check=True)
