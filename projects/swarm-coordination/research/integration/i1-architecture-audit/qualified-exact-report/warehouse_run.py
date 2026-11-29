"""Use the same reporting protocol against the pinned warehouse source."""
from pathlib import Path
from contextlib import closing
from tempfile import TemporaryDirectory
import json
import sys
from reporting import Query, Exact, init, export, consume, confirm, report_status

original=Path(sys.argv[1]).resolve()
import warehouse_scope as p
n=p.native
Q=Query('warehouse.0',p.OLD)

def once(root,when):
    db=root/'warehouse';peer=root/'remote'
    with closing(n.w.j.connect(db)) as c:
        n.w.init(c)
        p.install(c,p.GRANTS,True)
        init(c,'reader','receiver',Q)
        c.execute('CREATE TABLE report_binding(key TEXT PRIMARY KEY)')
        c.execute('INSERT INTO report_binding VALUES (?)',(Q.key,))
        c.executescript("""CREATE TRIGGER named_report AFTER INSERT ON receipt
             WHEN NEW.key='old-42'
             BEGIN INSERT INTO report(key,evidence) SELECT key, NEW.result FROM report_binding; END;""")
    n.invoke(db,'ambient',0,'abort',crash=52)
    n.invoke(db,'transition',*p.GRANTS[0])
    n.settle(db,p.GRANTS[0],9,when,'core')
    with closing(n.w.j.connect(db)) as c:
        assert report_status(c,Q)==('owed' if when=='after' else 'unavailable')
        out=p.consume(c,10,'core')
        assert out[0]==('historical' if when=='after' else 'fresh')
        msg=export(c,'reader',Q,json.loads)
        assert msg==Exact(Q,tuple(out[1])) and report_status(c,Q)=="owed"
        count=c.execute('SELECT count(*) FROM motion').fetchone()
        ack=consume(peer,msg)
        assert report_status(c,Q)=="owed" and consume(peer,msg)==ack
        assert confirm(c,'receiver',Q,ack,json.loads)
        assert report_status(c,Q)=="confirmed"
        assert c.execute('SELECT count(*) FROM motion').fetchone()==count

if __name__=='__main__':
    for when in ('before','after'):
        with TemporaryDirectory() as tmp:
            once(Path(tmp),when)
    print('Warehouse: the same exporter, idempotent receiver and acknowledgment check support native pre/post-commit exits.')
