"""Actuator-owned bit survives a coordinator exit and retirement of raw log."""
from pathlib import Path
from contextlib import closing
from tempfile import TemporaryDirectory
import json
import sqlite3
from subprocess import run
import sys
from reporting import Query, Exact, init, export, consume, confirm, report_status

fixture=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(fixture))
from coordinator import plant,open_db
from certificate import decoded,read

Q=Query('A.0','pulse:0/0/+1')

def issue(db,log,t,k,a,e,crash):
    r=run([sys.executable,'-B',str(fixture/'coordinator.py'),
           *map(str,(log,db,t,k,a,int(e),'direct',int(crash)))],
          text=True,capture_output=True)
    assert r.returncode==(73 if crash else 0),r.stderr
    return None if crash else json.loads(r.stdout)

def once(root,erasures,retain):
    db=root/'actuator';log=root/'planner';side=root/'side';peer=root/'receiver'
    assert plant(db,'start')==plant(side,'start','side')=='ready'
    with closing(sqlite3.connect(db,isolation_level=None)) as c:
        c.execute('CREATE TABLE history_scope(principal,incarnation,slot,epoch,action)')
        c.execute("INSERT INTO history_scope VALUES ('reader','A.0',0,0,1)")
        init(c,'reader' if retain else None,'receiver' if retain else None,Q)
        if retain:
            c.execute('CREATE TABLE report_binding(key TEXT PRIMARY KEY)')
            c.execute('INSERT INTO report_binding VALUES (?)',(Q.key,))
            c.execute("""CREATE TRIGGER first_pulse AFTER INSERT ON effects
                         WHEN NEW.slot=0 AND NEW.gen=0 AND NEW.a=1
                         BEGIN INSERT INTO report(key,evidence)
                               SELECT key,CAST(NEW.erased AS TEXT) FROM report_binding;
                         END""")
    for t,a in enumerate((1,1,-1,-1)):
        if t in (1,2):
            assert plant(db,'replace',t,3)=='replaced'
        ans=issue(db,log,t,min(t,2),a,t in erasures,t<3)
        if t==0:
            native=tuple(plant(db,'evaluate')[0][:4])
        if t==1:
            assert plant(side,'apply',0,0,1,0,'direct')==[0,0,-1,1]
        if t==3:
            assert ans==[0,0,4,4]
    state=plant(db,'evaluate')[0]
    assert plant(db,'observe')==[4,2,0,0]
    assert plant(db,'apply',0,0,1,0,'direct')==['denied']
    assert plant(db,'evaluate')[0]==state
    before=read(db,'reader','A.0',0,0,1)
    oracle=tuple(decoded(before)) # source direct report before raw retention changes
    assert oracle==native
    with closing(open_db(log)) as l:
        coordinator=[l.execute(x).fetchall() for x in
                     ('SELECT * FROM sent ORDER BY slot','SELECT * FROM replies')]
    with closing(sqlite3.connect(db,isolation_level=None)) as c:
        c.execute('DELETE FROM effects')
        assert read(db,'reader','A.0',0,0,1) is None
        decode=lambda evidence:decoded(int(evidence))
        msg=export(c,'reader',Q,decode)
        assert export(c,'other',Q,decode) is None
        assert export(c,'reader',Query('B.0',Q.obligation),decode) is None
        assert export(c,'reader',Query(Q.instance,'pulse:0/2/+1'),decode) is None
        assert export(c,'reader',Query(Q.instance,Q.obligation,'terminal'),decode) is None
        if not retain:
            assert msg is None and report_status(c,Q)=="unavailable"
        else:
            assert msg==Exact(Q,oracle) and report_status(c,Q)=="owed"
            b=c.execute('SELECT evidence FROM report WHERE key=?',(Q.key,)).fetchone()
            assert b==(str(before),) # only one binary payload value, not full state
            # Best direct inversion receives exactly the same qualified bit.
            direct=([1,1,0,1] if b==('1',) else [0,1,1,1])
            assert tuple(direct)==msg.value
            # One actual durable read/credit, then modeled loss of its ack.
            ack=consume(peer,msg)
            assert report_status(c,Q)=="owed"
            assert not confirm(c,'receiver',Q,Exact(Query('B.0',Q.obligation),ack.value),decode)
            assert not confirm(c,'receiver',Q,Exact(Q,(0,0,4,4)),decode)
            repeated=export(c,'reader',Q,decode)
            assert consume(peer,repeated)==ack
            # A withdrawal disallows a new transmission, not settlement
            # by the authentic receiver that already consumed this value.
            c.execute("DELETE FROM export_scope WHERE reader='reader'")
            assert export(c,'reader',Q,decode) is None
            assert not confirm(c,'other',Q,ack,decode)
            c.execute("DELETE FROM confirm_scope WHERE peer='receiver'")
            assert not confirm(c,'receiver',Q,ack,decode)
            assert report_status(c,Q)=="owed"
            c.execute('INSERT INTO confirm_scope VALUES (?,?)',('receiver',Q.key))
            assert confirm(c,'receiver',Q,ack,decode) and report_status(c,Q)=="confirmed"
            with closing(sqlite3.connect(peer)) as t:
                assert t.execute('SELECT count(*) FROM inbox').fetchone()==(1,)
    assert plant(db,'evaluate')==( [state,[]] )
    return state,coordinator,native,msg

def main():
    for hold in (False,True):
        data=[]
        for e in ((0,2),(1,3)):
            with TemporaryDirectory() as tmp:
                data.append(once(Path(tmp),e,hold))
        a,b=data
        assert a[:2]==b[:2] and a[2]!=b[2]
        assert (a[3]!=b[3])==hold
    print('Separate brake actuator: same terminal and controller journal; scoped owner bit supplies distinct exact replies.')
    print('Without the owner export, neither exact reply is licensed; terminal stops and independent work still pass.')

if __name__=='__main__':
    main()
