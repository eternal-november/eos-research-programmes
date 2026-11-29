import json,subprocess,sys,sqlite3
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from collections import Counter
from invoke import invoke
root=Path(__file__).resolve().parent

def run_one(db,side,arm,permission,reading):
    assert invoke(db,'init')=='ready'
    assert invoke(db,'first')=='applied'
    assert invoke(db,'issue',1,'enter',1)=='applied'
    with closing(sqlite3.connect(db)) as conn, conn:
        conn.execute('create table local_permit(name primary key,first,last)')
        if permission=='installed':
            conn.execute("insert into local_permit values ('recovery',2,5)")
    assert invoke(db,'fault',side)=='applied'
    own=invoke(db,'view','timely')
    body='2'+own[3][0].upper()
    assert own[3] in ('north','south')
    # The selected native broker actually dispatches each send. Q obtains
    # the source bytes, but neither sender reaches the remote receiver.
    w=subprocess.Popen([str(root/'wire')],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    def send(line):
        w.stdin.write(line+'\n');w.stdin.flush()
        return w.stdout.readline().strip()
    assert send(f'1 0 0 P Base {body}')=='-'
    copied=send(f'2 1 0 P Q {body}')
    assert copied==f'P:Q:{body}'
    assert send('3 0 0 Q Base '+copied.split(':')[2])=='-'
    # Sender state stays live across both delivery failures and execution.
    out=subprocess.check_output([sys.executable,'-B',str(root/'effect_worker.py'),
                                  str(db),arm,reading],text=True)
    w.stdin.close(); assert w.wait(timeout=10)==0; w.stdout.close()
    trace,r=json.loads(out)
    paid={q[0]:q[1] for q in r}
    if permission=='installed' and reading=='current':
        assert paid=={'D':2,'S':3,'O':5}
        assert trace==(['right','exit','west','west'] if side=='north' else ['left','exit','east','east'])
        assert json.loads(next(q[2] for q in r if q[0]=='O'))==([1,2,2] if side=='north' else [2,2,2])
    else:
        assert not trace and paid=={'D':2}
    y,log,_=invoke(db,'truth')
    assert y['phase']==6
    later=next(q for q in log if q[1].startswith('fault:'))
    assert json.loads(later[2])['image'][1][0][:2]==[2,2]
    assert json.loads(later[2])['work']==0
    return trace,r

def main():
    totals=Counter()
    with TemporaryDirectory() as d:
        for side,permission,reading in product(('north','south'),('absent','installed'),('missing','current')):
            db=Path(d)
            name=f'{side}-{permission}-{reading}'
            a=run_one(db/(name+'-f'),side,'frozen',permission,reading)
            b=run_one(db/(name+'-r'),side,'direct',permission,reading)
            assert a==b
            totals['profiles']+=1
            totals['joint']+=bool(a[0])
            totals['side']+=1
    print(json.dumps(totals,sort_keys=True))
if __name__=='__main__':main()
