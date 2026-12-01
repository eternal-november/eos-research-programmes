"""One onboard actor, with no authority over the source's future edit."""
from pathlib import Path
import json,sqlite3,sys
from hashlib import sha256
from model import A,B,H,D

with sqlite3.connect('controller.sqlite') as db:
    db.executescript('''
      create table if not exists image(k int primary key, digest text);
      create table if not exists debt(epoch int primary key, body text,
         early int, amend int, added text, paid int default 0, result text);
    ''')
    raw=Path(sys.argv[1]).read_bytes()
    book={tuple(o):(a,c) for o,a,c in json.loads(raw)}
    digest=sha256(raw).hexdigest()
    db.execute('insert or ignore into image values(0,?)',(digest,))
    assert db.execute('select digest from image').fetchone()==(digest,)

def ask(cmd,*args):
    with db:
        db.execute('begin immediate')
        if cmd=='open':
            epoch,body,capture=args
            past={'10':0,'11':1,None:None}[capture]
            assert db.execute('select epoch from debt where result is null').fetchone() is None
            db.execute('insert into debt(epoch,body,early) values(?,?,?)',(epoch,body,past))
            return [epoch,body]
        epoch,*args=args
        body,h,e,added,paid,result=db.execute(
            'select body,early,amend,added,paid,result from debt where epoch=?',(epoch,)).fetchone()
        if cmd=='admit':
            proposal,update=args
            assert proposal=='71' and added is None and result is None
            e={'20':0,'21':1,None:None}[update]
            a,_=book[(h,e)]
            db.execute('update debt set amend=?,added=? where epoch=?',(e,a,epoch))
            return a
        if cmd=='paid':
            [delivered]=args
            assert not paid and added!=D and delivered=='cfcfcfcfcfcf'
            db.execute('update debt set paid=1 where epoch=?',(epoch,))
            return True
        if cmd=='send':
            [marker]=args
            assert result is None and (paid or added==D)
            dst={'30':A,'31':B,None:'missing'}[marker]
            return [book[(h,e)][1][dst],body]
        if cmd=='close':
            [witness]=args
            assert result is None and (witness==body or witness is None)
            if witness is not None:
                db.execute('update debt set result=? where epoch=?',(witness,epoch))
            return witness
        if cmd=='read':
            return [epoch,body,h,e,added,paid,result]
        raise ValueError(cmd)

for s in sys.stdin:
    print(json.dumps(ask(*json.loads(s))),flush=True)
