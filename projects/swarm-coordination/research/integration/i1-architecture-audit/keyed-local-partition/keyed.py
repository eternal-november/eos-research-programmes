import json,sqlite3,subprocess,sys
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
root=Path(__file__).resolve().parent

def proc(db,op,*args,crash=False):
    r=subprocess.run([sys.executable,'-B',str(root/'worker_keyed.py'),str(db),op,*map(str,args)],capture_output=True,text=True)
    assert r.returncode==(82 if crash else 0),r.stderr
    return None if crash else json.loads(r.stdout)

def one(db,side,kind,arm):
    assert proc(db,'init')=='ready' and proc(db,'first')=='applied'
    assert proc(db,'crash-entry',kind,crash=True) is None
    with closing(sqlite3.connect(db)) as conn, conn:
        conn.execute('create table local_permit(name primary key,first,last)')
        conn.execute("insert into local_permit values ('recovery',2,5)")
    assert proc(db,'fault',side)=='applied'
    seen,log,_=proc(db,'truth')
    common=(seen['image'],seen['grant'],seen['phase'])
    assert seen['image'][1][0][:2]==[2,2]
    pkt='2'+proc(db,'view','timely')[3][0].upper()
    # Both remote dispatches fail, even though there is a real received
    # copy at Q. This fixed model does not deliver to Base.
    w=subprocess.run([str(root/'wire')],input=f'1 0 0 P Base {pkt}\n2 1 0 P Q {pkt}\n3 0 0 Q Base {pkt}\n',
                     capture_output=True,text=True,check=True)
    assert w.stdout.split()==['-',f'P:Q:{pkt}','-']
    if kind=='old':
        assert proc(db,'retry',1,'west')==['historical',1,[0,2,2]]
    else:
        assert proc(db,'retry',1,'west')==['stale',None]
    r=subprocess.check_output([sys.executable,'-B',str(root/'keyed_effect.py'),str(db),arm,'current'],text=True)
    trace,paid=json.loads(r)
    duties={line[0]:line[1:] for line in paid}
    assert duties['S'][0]==3 and duties['D'][0]==2
    if kind=='old':
        assert duties['O']==[1,'[0, 2, 2]']
        assert len(trace)==2
    else:
        assert duties['O']==[5,'[1, 2, 2]' if side=='north' else '[2, 2, 2]']
        assert len(trace)==4
    actual,trace_log,_=proc(db,'truth')
    assert actual['work']==7
    hall=next(x for x in trace_log if x[1].startswith('fault:'))
    assert json.loads(hall[2])['image'][1][0][:2]==[2,2]
    assert json.loads(hall[2])['work']==(2 if kind=='old' else 0)
    return common,trace,duties

with TemporaryDirectory() as d:
    for side in ('north','south'):
        matched=[]
        for kind in ('old','setup'):
            result=[]
            for arm in ('frozen','direct'):
                r=one(Path(d)/f'{side}-{kind}-{arm}',side,kind,arm)
                result.append(r)
            assert result[0]==result[1]
            matched.append(result[0][0])
            print(side,kind,result[0][1],result[0][2]['O'][0])
        assert matched[0]==matched[1]
