"""Role-local durable selection. No native effects and no simulator reads."""
import sys,json,sqlite3
from hashlib import sha256
from fractions import Fraction as Q
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from interfaces import RequestEvidence,HeldRoute
from profiles import commission,prepare,at_use

mission,decision,use=sys.argv[1:]
decision,use=map(Q,(decision,use))
image=sha256()
for part in ('dispatcher.py','interfaces.py','profiles.py','kernel.py'):
    image.update(sha256((ROOT/part).read_bytes()).digest())
with sqlite3.connect('role.sqlite') as db:
    db.executescript('''
      create table if not exists image(id int primary key, mission text not null, decide text not null, use_at text not null, code_sha256 text not null);
      create table if not exists staged(id int primary key, profile text not null, method text not null,
          place text, observed text);
    ''')
    local=(mission,str(decision),str(use),image.hexdigest())
    db.execute('insert or ignore into image values(0,?,?,?,?)',local)
    if db.execute('select mission,decide,use_at,code_sha256 from image').fetchone()!=local:
        raise ValueError('different installation or cut')

def bound(value, cls, times):
    if value is None:return None
    b=dict(value)
    for t in times:b[t]=Q(b[t])
    return cls(**b)

def unpack(observed):
    if not isinstance(observed,dict) or set(observed) not in (
        {'request','held'}, {'request','held','transport_echo'}):
        raise ValueError('bad local observation')
    return (bound(observed['request'],RequestEvidence,('delivered_at',)),
            bound(observed['held'],HeldRoute,('delivered_at','valid_through')))

def ask(op,*args):
    with db:
        db.execute('begin immediate')
        if op=='install':
            profile,method=args
            if method not in ('scoped','literal'):raise ValueError('unknown method')
            previous=db.execute('select profile,method,place from staged').fetchone()
            if previous is not None:
                if previous[:2]!=(profile,method):
                    return {'kind':'refused','why':'different profile already installed'}
                return {'kind':'installed','place':previous[2]}
            place=prepare(commission(mission,profile),reference=method=='literal')
            db.execute('insert into staged values(0,?,?,?,NULL)',(profile,method,place))
            return {'kind':'installed','place':place}
        row=db.execute('select profile,method,observed from staged').fetchone()
        if row is None:raise ValueError('no installed profile')
        profile,method,observation=row
        if op=='record':
            [observed]=args
            unpack(observed)
            capture=json.dumps(observed,sort_keys=True,separators=(',',':'),allow_nan=False)
            if observation is not None and observation!=capture:
                return {'kind':'refused','why':'different observation already recorded'}
            if observation is None:
                db.execute('update staged set observed=? where id=0',(capture,))
            return {'kind':'recorded'}
        if op=='resolve':
            if args or observation is None:raise ValueError('no observed cut')
            observed=json.loads(observation)
            request,proof=unpack(observed)
            answer=at_use(commission(mission,profile),request,proof,decision,use,reference=method=='literal')
            # This field is returned only for compatibility with the
            # source runner. The role decision never consumes it.
            if 'transport_echo' in observed:answer['transport_echo']=observed['transport_echo']
            return answer
        raise ValueError('unknown command')

if __name__=='__main__':
    for line in sys.stdin:print(json.dumps(ask(*json.loads(line)),sort_keys=True),flush=True)
