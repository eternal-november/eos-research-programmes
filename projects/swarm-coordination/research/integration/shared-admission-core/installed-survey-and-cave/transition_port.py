"""Closed, local receipt-to-effect transition engine, independent of plant."""
import json,sqlite3,sys
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
policy,tag,role=sys.argv[1:4]
raw=Path(policy).read_bytes()
rules=json.loads(raw)[tag][role]
db=sqlite3.connect('receiver.sqlite')
with db:
    db.executescript('''
       create table if not exists installation(code text not null, book text not null, tag text not null, role text not null);
       create table if not exists facts(key text primary key, wire text, stamp text not null);
    ''')
    bound=(sha256(Path(__file__).read_bytes()).hexdigest(),sha256(raw).hexdigest(),tag,role)
    prior=db.execute('select * from installation').fetchall()
    if prior:assert prior==[bound]
    else:db.execute('insert into installation values(?,?,?,?)',bound)

def transact(row):
    if row==['identity']:
        return db.execute('select code,book,tag,role from installation').fetchone()
    if row==['audit']:
        return db.execute('select key,wire,stamp from facts order by key').fetchall()
    if not isinstance(row,list) or len(row)!=5:return None
    op,source,dest,body,when=row
    if op not in rules or dest!=role or type(when) is not str:return None
    law=rules[op]
    if source not in law['from'] or body!=law['wire']:return None
    t=Q(when)
    if t<Q(law['start']) or t>Q(law['end']):return None
    with db:
        db.execute('begin immediate')
        # Every installed vertex is local; callers cannot add arbitrary
        # premises to a rule, and the rule book cannot be replaced on resume.
        for key in law['need']:
            x=db.execute('select stamp from facts where key=?',(key,)).fetchone()
            if x is None or Q(x[0])>t:return None
        entry=db.execute('select wire,stamp from facts where key=?',(op,)).fetchone()
        if entry is not None:
            return law['yield'] if law['replay'] and entry[0]==body and Q(entry[1])<=t else None
        db.execute('insert into facts values (?,?,?)',(op,body,str(t)))
        return law['yield']

for line in sys.stdin:print(json.dumps(transact(json.loads(line))),flush=True)
