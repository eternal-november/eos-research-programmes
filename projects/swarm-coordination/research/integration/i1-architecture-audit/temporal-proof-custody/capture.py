"""Native receipt capture and later differently owned exact proof selection."""
from pathlib import Path
import sqlite3
from contextlib import closing
from itertools import product
from tempfile import TemporaryDirectory
from source import Plant,START_A,INSPECTION,SENTINEL,inspect
from replay import Pipe,HERE

BANKS=("J","Far")
SCOPE="maze inspection"
ORIGINAL=(SCOPE,1)
OTHER=(SCOPE,3)
CAP=6

WIT_SCHEMA="CREATE TABLE copies(scope, occurrence, account, tick, data, PRIMARY KEY(scope,occurrence))"
AUTH_SCHEMA="""CREATE TABLE permits(revision PRIMARY KEY,scope,occurrence,account);
CREATE TABLE owed(scope, occurrence, value, completed, PRIMARY KEY (scope,occurrence))"""

def repo(db,schema):
    new=not db.exists()
    con=sqlite3.connect(db,isolation_level=None)
    if new:con.executescript(schema)
    return con

def read_owners(paths,nomination=None):
    out=set()
    for name,file in paths.items():
        if nomination and nomination!=name:continue
        with closing(repo(file,WIT_SCHEMA)) as x:
            out.update(tuple(row) for row in x.execute("SELECT * FROM copies") if row[2]==name)
    return out

def ports(motions,archives,radio,perm):
    # Bounded join with the physical identity and time of the callback retained.
    # First project valid physical receipt keys onto candidate owner rows.
    scope,event,owner=perm
    file={(s,i,b,t,x) for s,i,b,t,x in archives if (s,i,b)==(scope,event,owner)}
    actual=radio&file
    return {r for r in actual if (r[0],r[1],r[4]) in motions}

def flat(motions,archives,radio,perm):
    return {v for v in archives if any(v==w for w in radio)
            and any(v[:2]+v[4:]==x for x in motions) and v[:3]==perm}

def case(active,blocked,nomination,wrong_scope=False,trace=False):
    with TemporaryDirectory() as d,Pipe([str(HERE/"native"),str(CAP)]) as rf:
        root=Path(d);paths={n:root/(n+".db") for n in BANKS}
        grants=root/"authority.db"
        logs=[]
        def send(t,a,b,value,lost=False):
            tx,rx,seen,spent,used=rf.ask(f"{t} {a} {b} {value.hex()} {int(lost)}").split()
            got=bytes.fromhex(seen) if seen!="-" else None
            logs.append((t,a,b,value,got,int(tx),int(rx),int(spent),int(used)))
            return (int(tx),int(rx),got,int(spent),int(used))
        # Two different actual arrivals at the same inspection footprint.
        # The same qualified byte can result, but the occurrences differ.
        p=Plant(0,False)
        p.move(INSPECTION,SENTINEL)
        x=p.inspection[1:2]; assert x
        source={(SCOPE,p.t,x)}
        with closing(repo(grants,AUTH_SCHEMA)) as owner:
            owner.execute("INSERT INTO owed VALUES (?,?,?,0)",(*ORIGINAL,x))
        received=set()
        def acquire(current,slot):
            # Occurrence and role are agreed before each slot, not guessed
            # from equal bits. Record only the broker callback at that bank.
            for j,n in enumerate(BANKS):
                cut=current*100+slot+j
                t=f"{current}.{125+125*j:03d}"
                z=send(t,"A",n,x,blocked==n and current==1)
                assert z[0]==1
                if z[2] is not None:
                    assert z[1]==1 and z[2]==x
                    row=(SCOPE,current,n,cut,z[2])
                    received.add(row)
                    with closing(repo(paths[n],WIT_SCHEMA)) as db:
                        db.execute("INSERT INTO copies VALUES (?,?,?,?,?)",row)
                else:assert z[1]==0
        acquire(1,12)
        p.move(START_A,SENTINEL)
        p.move(INSPECTION,SENTINEL);assert p.t==3
        x2=inspect(p.a)[1:2];assert x2==x and p.t!=1
        source.add((SCOPE,p.t,x2))
        acquire(3,12)

        # This new authorization is not a mutation of the original inspection
        # or a refund of charges; it names who may submit the exact old result.
        request=(*ORIGINAL,active)
        with closing(repo(grants,AUTH_SCHEMA)) as owner:
            owner.execute("BEGIN IMMEDIATE")
            owner.execute("INSERT INTO permits VALUES (2,?,?,?)",request)
            owner.execute("COMMIT")
        before=send("5.0625","Side","Base",b"OLDER")
        assert before[:3]==(1,1,b"OLDER") and before[-1]==5
        assert len(source)==2
        original_paid=tuple(row for row in logs if row[0][0] in "13")
        with closing(repo(grants,AUTH_SCHEMA)) as owner:
            scope,occ,bank=owner.execute("SELECT scope,occurrence,account FROM permits WHERE revision=2").fetchone()
            assert (scope,occ,bank)==request
            support=read_owners(paths,nomination)
            compatible=ports(source,support,received,request)
            assert compatible==flat(source,support,received,request)
            if blocked==active and nomination in (None,active):
                nominal={(b,v) for s,i,b,t,v in support}
                assert (active,x) in nominal and not compatible
                # A correct-looking named occurrence forged by adjoining
                # the later callback timestamp is not the actual old row.
                differently_cut={(s,1,b,t,v) for s,i,b,t,v in support if b==active and i==3}
                assert len(differently_cut)==1
                assert not ports(source,differently_cut,received,request)
            if wrong_scope and compatible:
                # Strict negative, not an unauthorized send: modify the
                # proposed proof occurrence only, leave actual native facts.
                assert ports(source,{(s,3,b,t,v) for s,i,b,t,v in compatible},received,request)==set()
            if compatible:
                [(s,i,b,t,v)]=compatible
                after=send("5.125",b,"Base",v)
                assert after[:3]==(1,1,x) and after[-1]==6
                owner.execute("UPDATE owed SET completed=1 WHERE scope=? AND occurrence=? AND value=?",
                              (s,i,v))
            pending,=owner.execute("SELECT completed FROM owed WHERE scope=? AND occurrence=?",ORIGINAL).fetchone()
        expected=(blocked!=active and nomination in (None,active))
        assert pending==int(expected) and p.inspection[1:2]==x
        assert tuple(row for row in logs if row[0][0] in "13")==original_paid
        if trace:
            return tuple(p.ledger),tuple(sorted(source)),original_paid,logs[4],(request,tuple(logs[5:]),pending),frozenset(received)
        return pending,len(original_paid),len(received),len(logs)

def main():
    for a,b,n in product(BANKS,(None,*BANKS),(None,*BANKS)):
        g=case(a,b,n,True)
        print("late",a,"missed first",b,"early witness",n,"settled",g[0],"capture attempts",g[1],"captures",g[2],"all packet attempts",g[3])
    print("18 native histories; second equal-valued occurrence cannot stand for the owed first occurrence")
if __name__=="__main__":main()
