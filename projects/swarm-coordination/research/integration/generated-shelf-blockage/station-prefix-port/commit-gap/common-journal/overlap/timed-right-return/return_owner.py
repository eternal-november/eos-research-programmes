"""Two durable role-local owners; a transfer changes a right, not a promise."""
from fractions import Fraction as Q
from pathlib import Path
import sys,json,sqlite3
sys.path.insert(0,str(Path(__file__).resolve().parent))
from window import advise
role,check,n,first_end,last_use,surface_cut=sys.argv[1:]
epoch=int(n)
assert role in ('A','B') and check in ('scoped','literal','no-fence','custody-release','inband')
first_end,finish,surface=map(Q,(first_end,last_use,surface_cut))
assert first_end<surface<=finish
db=sqlite3.connect('local.sqlite')
with db:
    db.executescript('''
      create table if not exists saved(k int primary key,config text,phase text,seq int,closed int,
       promised int,done int,last text);
      create table if not exists payload(k int primary key,frame text);
      create table if not exists booking(k int primary key,port text,cut text);
    ''')
    conf=json.dumps(sys.argv[1:])
    db.execute('insert or ignore into saved values(0,?,?,0,0,0,0,?)',
               (conf,'held' if role=='A' else 'empty','0'))
    assert db.execute('select config from saved').fetchone()==(conf,)

def act(cmd,cut,*args):
    cut=Q(cut)
    with db:
        db.execute('begin immediate')
        phase,seq,closed,promised,done,last=db.execute(
            'select phase,seq,closed,promised,done,last from saved').fetchone()
        assert cut>=Q(last)
        db.execute('update saved set last=?',(str(cut),))
        if cmd=='book-return':
            [qualified,footprint,options]=args
            if role!='B' or phase!='held' or seq!=1 or qualified!=[epoch,'P','88']:
                return None
            planned=advise(footprint,options,check)
            if planned:
                db.execute('insert into booking values(0,?,?)',planned)
            return planned
        if cmd=='send-right':
            s,port=args
            p=('A','B') if s==1 else ('B','A')
            assert role==p[0] and s in (1,2) and ((cut<=first_end)==(s==1))
            if s==2 and check!='inband':
                row=db.execute('select port,cut from booking where k=0').fetchone()
                if row!=(port,str(cut)):return None
            if phase=='held' and not closed and seq==s-1:
                db.execute("update saved set phase='outbox',seq=?",(s,))
            elif phase!='outbox' or seq!=s:return None
            return [epoch,s,*p,('83' if s==1 else '84')]
        if cmd=='install':
            [delivered]=args
            s=1 if role=='B' else 2
            p=('A','B') if s==1 else ('B','A')
            if delivered!=[epoch,s,*p,('83' if s==1 else '84')] or ((cut<=first_end)!=(s==1)):
                return False
            if phase=='held' and seq==s:return True
            if (phase,seq)!=('empty' if s==1 else 'outbox',s-1): return False
            db.execute("update saved set phase='held',seq=?",(s,))
            return True
        if cmd=='hold-proof':
            assert role=='A' and first_end<cut<finish and phase=='outbox' and not promised
            db.execute('update saved set promised=1')
            return [epoch,'A',str(finish),'85']
        if cmd=='close':
            assert role=='A'
            old_owed=not done and cut<=finish
            if check=='literal':
                pending=[('finish surface report',finish)] if promised and not done else []
                old_owed=any(cut<=at for _,at in pending)
                allowed=not old_owed
            else:
                allowed=not (promised and old_owed)
            if check=='no-fence':allowed=True
            if check=='custody-release' and db.execute('select frame from payload').fetchone():
                allowed=True
            if closed or phase!='held' or seq!=2 or not allowed:return False
            db.execute("update saved set phase='spent',closed=1")
            return True
        if cmd=='in':
            [wire]=args
            if closed or not promised or cut>finish or wire!='53070c010201':return None
            db.execute('insert into payload values(0,?)',(wire,))
            return wire
        if cmd=='out':
            if closed or not promised or cut>finish:return None
            before=db.execute('select frame from payload').fetchone()
            return before[0] if before else None
        if cmd=='complete':
            [wire]=args
            # Trusted native surface-to-owner receipt adapter. The wire
            # field here is only the observed one-byte callback.
            if not promised or done or cut<=surface or wire!=['B',epoch,'87']:return False
            assert db.execute('select frame from payload').fetchone() is not None
            db.execute('update saved set done=1')
            return True
        if cmd=='snapshot':
            r=db.execute('select frame from payload').fetchone()
            return r[0] if r else None
        if cmd=='read':return [phase,seq,closed,promised,done]
        raise ValueError(cmd)
for line in sys.stdin: print(json.dumps(act(*json.loads(line))),flush=True)
