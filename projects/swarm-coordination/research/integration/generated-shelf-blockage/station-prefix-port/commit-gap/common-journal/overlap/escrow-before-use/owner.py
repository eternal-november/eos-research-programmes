"""One locally durable civil intake owner. No shared database or re-mint on silence."""
import json,sqlite3,sys
from fractions import Fraction as Q

role,kind,epoch,transfer_deadline,closure_cut,protected_through=sys.argv[1:]
assert role in ('A','B','R') and kind in ('fixed','transferable','unconstrained')
epoch=int(epoch)
td,cl,finish=map(Q,(transfer_deadline,closure_cut,protected_through))
assert td<cl<finish
with sqlite3.connect('local.sqlite') as db:
    db.executescript('''
      create table if not exists image(k int primary key,config text);
      create table if not exists owner(id int primary key, phase text, ticket int, closed int, last text);
      create table if not exists custody(epoch int primary key, frame text not null);
    ''')
    config=json.dumps(sys.argv[1:])
    db.execute('insert or ignore into image values(0,?)',(config,))
    assert db.execute('select config from image').fetchone()==(config,)
    db.execute('insert or ignore into owner values(0,?,0,0,?)',
               ('held' if role=='A' or kind=='unconstrained' else 'empty','0'))

def act(cmd,at,*args):
    at=Q(at)
    with db:
        db.execute('begin immediate')
        phase,ticket,closed,last=db.execute('select phase,ticket,closed,last from owner').fetchone()
        assert at>=Q(last)
        db.execute('update owner set last=?',(str(at),))
        if cmd=='give':
            assert kind=='transferable' and role=='A' and at<=td and not closed
            if phase=='outbox':
                return [epoch,ticket,'A','B','83']
            if phase!='held':return None
            ticket+=1
            db.execute("update owner set phase='outbox',ticket=?",(ticket,))
            return [epoch,ticket,'A','B','83']
        if cmd=='install':
            assert kind=='transferable' and role=='B'
            [p]=args
            if at>td or p!=[epoch,1,'A','B','83']:return False
            if phase in ('held','spent'):return ticket==1
            assert phase=='empty'
            db.execute("update owner set phase='held',ticket=1")
            return True
        if cmd=='close':
            assert cl<=at<=finish
            if phase=='spent':return True
            if phase!='held':return False
            db.execute("update owner set phase='spent',closed=1")
            return True
        if cmd=='fence':
            # No future right can be installed over this interval. An
            # outgoing durable transfer already retired the sender.
            if not td<at<=finish or closed or phase not in ('empty','outbox'):return None
            return [epoch,role,str(finish), '85' if role=='A' else '86']
        if cmd=='custody':
            [frame]=args
            if closed or at>finish or frame!='53070c010201':return None
            db.execute('insert or ignore into custody values(?,?)',(epoch,frame))
            assert db.execute('select frame from custody where epoch=?',(epoch,)).fetchone()==(frame,)
            return frame
        if cmd=='read':
            return [phase,ticket,closed]
        raise ValueError(cmd)
for line in sys.stdin:
    print(json.dumps(act(*json.loads(line))),flush=True)
