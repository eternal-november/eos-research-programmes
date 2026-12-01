"""Successor policy observes the actual delivered grant, not issuer acceptance."""
import sys,json,sqlite3
s=int(sys.argv[1]);key=bytes((s,12,1))
db=sqlite3.connect('local.sqlite')
db.execute('create table state (offer blob,grant blob)')
db.execute('insert into state values(null,null)')
F=b'F'+key+bytes([2,2]); G=b'G'+key+bytes([2,2])
def hx(msg):return bytes.fromhex(msg) if msg else None
def process(line):
    op,*args=line
    if op=='offer':
        if hx(args[0])!=F:return None
        with db:db.execute('update state set offer=?',(F,))
        return F.hex()
    if op=='grant':
        old,=db.execute('select offer from state').fetchone()
        if old==F and hx(args[0])==G:
            with db:db.execute('update state set grant=?',(G,))
            return G.hex()
        return None
    if op=='reply':
        g,=db.execute('select grant from state').fetchone()
        out=hx(args[0])
        if g==G and out and len(out)==6 and out[:1]==b'\x01' and out[1:4]==key:return out.hex()
        return None
    assert op=='status'
    offer,grant=db.execute('select offer,grant from state').fetchone()
    return bool(offer),bool(grant)
for line in sys.stdin:print(json.dumps(process(json.loads(line))),flush=True)
db.close()
