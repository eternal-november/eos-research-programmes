"""Compare volatile and durable binding at an actual process replacement."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import itertools
import sqlite3
import sys
import replay
import os

HERE=Path(__file__).resolve().parent
def cmd(*args):
    return [sys.executable,__file__,sys.argv[1],*map(str,args)]
def put(path,expected):
    db=sqlite3.connect(path)
    db.execute('create table binding (name text primary key, gen integer not null)')
    db.execute('insert into binding values (?, ?)', ('a/g/12',expected))
    db.commit()
    os._exit(23)  # real exit, no Python cleanup
def get(path,obs,unsafe_default):
    if Path(path).exists():
        with sqlite3.connect(path) as db:
            expected=db.execute('select gen from binding where name=?',('a/g/12',)).fetchone()[0]
    else:
        expected=0 if unsafe_default else None
    print(16 if expected is not None and obs==f'P:{expected}v' else 17)
def packet(tag):
    # 2 B archive at 0; 2 B veto frame at 2; 2 B maintenance at 3.
    # Only the application action-to-tag relation varies.
    data=f'6 3 0 1 Q xx 2 1 P {tag}v 3 1 Q dd\n'
    row=run([str(HERE/'transport')],input=data,text=True,capture_output=True,check=True).stdout.split()
    assert row==['Q:xx',f'P:{tag}v','Q:dd']
    return row[1]
def child_read(p,obs,unsafe):
    return int(run(cmd('get',p,obs,int(unsafe)),text=True,capture_output=True,check=True).stdout)
def main():
    total=0
    for persist,newgen,reuse,current in itertools.product((False,True),repeat=4):
        # newgen denotes whether authority moved to a new logical generation.
        # On a reuse variant the associated short token is still 0, even
        # though the full action identity changed behind it.
        expected=1 if newgen and not reuse else 0
        old=0
        if not current and not newgen: continue  # no distinct old generation
        tag=expected if current else old
        block=current  # a genuine veto for current action; old veto may be stale
        delivered=packet(tag)
        with TemporaryDirectory() as d:
            db=Path(d)/'bindings.sqlite'
            if persist:
                r=run(cmd('put',db,expected))
                assert r.returncode==23
            guarded=child_read(db,delivered,False)
            unchecked=child_read(db,delivered,True)
            assert guarded==(16 if persist and tag==expected else 17)
            if not block and persist and reuse:
                assert not replay.worker(block,guarded)
            elif not block:
                assert replay.worker(block,guarded)
            if not block and not persist:
                assert not replay.worker(block,unchecked)
        total+=1
    assert packet(0)==packet(0)
    print('native-delivery and process-replacement cases:',total)
    print('tag reuse after a real worker exit aliases an obsolete veto with a current veto')
    print('persisting unique current binding rejects old tag; missing binding cannot safely default')
if __name__=='__main__':
    if len(sys.argv)==2: main()
    elif sys.argv[2]=='put':put(sys.argv[3],int(sys.argv[4]))
    elif sys.argv[2]=='get':get(sys.argv[3],sys.argv[4],bool(int(sys.argv[5])))
