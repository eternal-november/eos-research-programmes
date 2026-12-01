"""A local admission port consumes one actually delivered scoped route permit."""
import json,sys,sqlite3
from contextlib import closing

def accept(msg):
    if msg is None:return 'pending'
    # The trusted simulation ingress already identifies the issuing port,
    # not every string emitted by an arbitrary publisher.
    sender,recipient,frame=msg
    if (sender,recipient,frame)!=('P','J','56070c010201'):return 'pending'
    with closing(sqlite3.connect('local-admission.sqlite')) as c, c:
        c.execute('create table if not exists admitted(job primary key)')
        inserted=c.execute("insert or ignore into admitted values ('cave-survey')").rowcount
        return 'enter' if inserted else 'pending'

for line in sys.stdin:
    print(json.dumps(accept(json.loads(line))),flush=True)
