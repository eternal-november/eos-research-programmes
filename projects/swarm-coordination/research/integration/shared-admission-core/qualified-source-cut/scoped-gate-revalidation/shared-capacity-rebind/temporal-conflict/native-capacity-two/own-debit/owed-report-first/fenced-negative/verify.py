from itertools import product
from subprocess import check_output
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,sqlite3
ROOT=Path(__file__).resolve().parent

def checked(prior,queue,mode,tail):
    old=prior=='old'
    late=queue=='inflight' or (queue=='queued' and mode not in ('joint','filter'))
    fence=mode in ('joint','sink')
    local=tail=='local'
    defined={'Base':old or ((late or local) and not fence),'Spill':not old}
    expect=(1+int(late),int(fence and not old)*(int(late)+int(local)),int(not late),1 if late else 2)
    with TemporaryDirectory() as tmp:
        shutil.copy(ROOT/'sink.py',tmp)
        got=tuple(map(int,check_output([ROOT/'deferred',prior,queue,mode,tail],cwd=tmp,text=True).split()))
        effects={}
        for d in Path(tmp).glob('*.db'):
            with sqlite3.connect(d) as db:
                effects.update({d.stem:db.execute("SELECT value FROM Effect WHERE q='Q'").fetchone()})
        assert got==expect,(prior,queue,mode,got,expect)
        assert effects.get('Base') == (('settlement/Base',) if defined['Base'] else None)
        assert effects.get('Spill') == (('settlement/Spill',) if defined['Spill'] else None)
        return sum(defined.values()), bool(got[2])

res={p:checked(*p) for p in product(('pending','old'),('queued','none','inflight'),('read','sink','filter','joint'),('none','local'))}
assert res['pending','queued','read','none']==(2,False)
assert res['pending','queued','sink','none']==(1,False)
assert res['pending','queued','filter','none']==(1,True)
assert res['pending','queued','joint','none']==(1,True)
assert res['pending','inflight','filter','none']==(2,False)
assert res['pending','inflight','joint','none']==(1,False)
assert res['pending','queued','read','local']==(2,False)
assert res['pending','queued','filter','local']==(2,True)
assert res['pending','queued','sink','local']==(1,False)
assert res['pending','queued','joint','local']==(1,True)
assert all(x[0]==1 for p,x in res.items() if p[0]=='old')
print(len(res),"exact native and direct traces, with independently durable modeled sinks")
print("the joint guard preserves queued-case settlement plus maintenance; outside ingress it cannot refund airtime")
print("the already settled original remains exact across all modes")
