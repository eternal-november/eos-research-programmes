"""Prepare two replicas of the original simulator, only one with observer changes."""
from pathlib import Path
from shutil import copy2
ROOT=Path(__file__).resolve().parent
def replace_once(src,old,new):
    assert src.count(old)==1,old
    return src.replace(old,new)
def materialize(dest,adapt):
    dest.mkdir()
    for n in ('clock_law.py','worker.py','bridge.py','PORTAL.jsonl','trace.py'):
        copy2(ROOT/'inputs'/n,dest/n)
    if not adapt:return
    for n,source in [('inherited_clock.py', ROOT/'inputs'/'clock_law.py'),
                     ('observer_kernel.py',ROOT/'observer_kernel.py')]:
        copy2(source,dest/n)
    f=dest/'clock_law.py'
    with f.open('a') as out:
        out.write('\nfrom observer_kernel import transported,UnqualifiedContext\n')
    f=dest/'bridge.py'
    bridge=replace_once(f.read_text(),'from clock_law import source,fit,earliest_after,deny,transported',
      'from clock_law import source,fit,earliest_after,deny,transported\nfrom observer_kernel import SCHEMA')
    f.write_text(replace_once(bridge,'INSERT INTO ActiveClock VALUES (6);\n         """)',
      'INSERT INTO ActiveClock VALUES (6);\n         """ + SCHEMA)'))
    f=dest/'worker.py'
    worker=replace_once(f.read_text(),
        '            if rule==\'unbound\':',
        """            if rule=='bounded':
                from observer_kernel import UnqualifiedContext
                try:
                    limits=transported(db)
                except UnqualifiedContext:
                    # No inferred effect, no named receipt, so the duty remains owed.
                    db.execute('ROLLBACK')
                    os._exit(54)
            elif rule=='unbound':""")
    worker=replace_once(worker,
        """            else:
                echo=db.execute("SELECT s,g,r FROM Echo WHERE era=? ORDER BY s",(source_era,)).fetchall()
            assert echo
            limits=transported(db) if rule=='bounded' else fit(echo) if rule=='unbound' else Bounds(0,0)""",
        """                assert echo
                limits=fit(echo)
            else:
                assert db.execute("SELECT 1 FROM Echo WHERE era=? LIMIT 1",(source_era,)).fetchone()
                limits=Bounds(0,0)""")
    f.write_text(worker)
