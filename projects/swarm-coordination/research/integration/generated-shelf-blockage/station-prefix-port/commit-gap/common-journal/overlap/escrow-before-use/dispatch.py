"""Courier reads a durable local proof, never a private owner state."""
from pathlib import Path
from fractions import Fraction as Q
import json,sqlite3,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from policy import select,choose_offer

decision,use=map(Q,sys.argv[1:])
db=sqlite3.connect('local.sqlite')
with db:
    db.execute('create table if not exists book(k int primary key, mode text, style text,dest text,cues text)')

def ask(cmd,*args):
    with db:
        db.execute('begin immediate')
        if cmd=='stage':
            mode,style=args
            offered=choose_offer(mode,style)
            db.execute('insert into book values(0,?,?,?,NULL)',(mode,style,offered))
            return offered
        mode,style,dest,raw=db.execute('select mode,style,dest,cues from book where k=0').fetchone()
        if cmd=='observe':
            assert raw is None
            [cues]=args
            db.execute('update book set cues=? where k=0',(json.dumps(cues),))
            return True
        assert cmd=='resume'
        cues=json.loads(raw)
        old,cert=cues
        protected=None
        if cert:
            src,e,at,end,wire=cert
            if (src=='P' and e==1 and Q(at)<=decision<use<=Q(end)
                and wire in ('85','86')):
                protected={'85':'A','86':'B'}[wire]
        return [select(mode,(old,protected),style),cues]
for line in sys.stdin:
    print(json.dumps(ask(*json.loads(line))),flush=True)
