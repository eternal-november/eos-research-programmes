"""Persist courier's pending continuation; no access to owner's mailbox."""
import json,sqlite3,sys
from fractions import Fraction as Q
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from continuation import select

db=sqlite3.connect(Path('courier.db'))
db.executescript('''
 create table if not exists continuation(epoch int primary key, offer text, body text not null, plan text, paid int, seen text);
''')

def act(cmd,epoch,*a):
    assert epoch==1 # one authorized amendment occurrence in this source envelope
    with db:
        db.execute('begin immediate')
        if cmd=='stage':
            endpoints,body,prior,style,forced=a
            assert len(bytes.fromhex(body)) in (5,6) and prior in (None,'45')
            used=len(bytes.fromhex(prior)) if prior else 0
            dest,plan=select(endpoints,style,used,len(bytes.fromhex(body)))
            if forced:dest,plan='J',{}
            db.execute('insert into continuation values(?,?,?,?,0,NULL)',(epoch,dest,body,json.dumps(plan)))
            return [dest,used]
        [dest,body,plan,paid,proof]=db.execute('select offer,body,plan,paid,seen from continuation where epoch=?',(epoch,)).fetchone()
        if cmd=='paid':
            [delivered]=a
            assert dest and not paid and delivered==body
            db.execute('update continuation set paid=1 where epoch=?',(epoch,))
            return True
        if cmd=='read':
            return [dest,paid,proof]
        if cmd=='cue':
            [rx]=a
            assert not proof and (paid or dest is None)
            # Closed fixture access adapter passes the actual P-to-J
            # delivery. Binding by epoch, sender and allowed use cut is
            # part of this interface, not a claim of radio authenticity.
            if rx is None:return 'hold'
            src,sent_epoch,at,wire=rx
            if src!='P' or sent_epoch!=epoch or Q(at)!=Q(sys.argv[1]) or wire not in ('30','31'):
                return 'hold'
            db.execute('update continuation set seen=? where epoch=?',(wire,epoch))
            return json.loads(plan).get({'30':'absent','31':'landed'}[wire],'hold')
        raise ValueError(cmd)

for line in sys.stdin:
    print(json.dumps(act(*json.loads(line))),flush=True)
