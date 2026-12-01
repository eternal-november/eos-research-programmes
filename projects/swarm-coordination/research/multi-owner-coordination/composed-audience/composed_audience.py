"""Two independently held report receipts and one actual rebinding authority."""
from collections import Counter
from contextlib import contextmanager
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys

from quotient import robust_gate
from radio_io import Radio

X,Y,S,Z=1,2,4,8
OLD=("Side","Private")
B,C="B","C"

@contextmanager
def tx(path):
    with sqlite3.connect(path) as conn:
        conn.execute("begin immediate")
        yield conn

def value(row,world):
    return (row&world).bit_count()%2

def commit_prefix(path, seq, took_effect):
    with tx(path) as c:
        c.execute("create table closed (seq integer primary key, delivered integer)")
        c.execute("insert into closed values(?,?)",(seq,int(took_effect)))

def issued_notice(path,replacement_scope):
    with tx(path) as c:
        seq,delivered=c.execute("select seq,delivered from closed").fetchone()
    return bytes((2*(seq if replacement_scope=="current" else seq-1)+delivered,))

def role_authority(path,choice):
    with tx(path) as c:
        c.execute("create table menus (seq integer primary key,pin blob)")
        c.execute("insert into menus values (2,?)",(bytes((4+choice,)),))
    with tx(path) as c:
        return c.execute("select pin from menus where seq=2").fetchone()[0]

def choices(known):
    return (True,False) if known is None else (known,)

def same_views(known):
    return [tuple((r,) if received else () for r,received in zip((X,Y),status))
            for status in product(*(choices(x) for x in known))]

def direct_gate(known, report, target):
    if target==C:return True
    for a,b in product(*(choices(x) for x in known)):
        rows=([X] if a else [])+([Y] if b else [])+[report]
        layers=[]
        for s in range(2):
            layers.append(Counter(tuple(value(r,w) for r in rows)
                                  for w in range(16) if value(S,w)==s))
        if layers[0]!=layers[1]:return False
    return True

def profile_gate(known, report,target):
    if target==C:return True
    return robust_gate(same_views(known),report,S)

def play(path,world,report,loss,notices,access,role_lost,mode):
    a=Radio(3)
    old=[]
    try:
        for i,sender in enumerate(OLD):
            row=(X,Y)[i]
            payload=bytes((16+2*i+value(row,world),))
            actual=a.send(("0.125","0.25")[i],sender,B,payload,off=loss[i])[2]
            assert bool(actual)==(not loss[i])
            old.append(actual)
            commit_prefix(path/f"prior-{i}.db",1,actual is not None)

        # The earlier mandatory maintenance sequence is already open.
        with tx(path/"effects.db") as c:
            c.execute("create table owed (duty text primary key, receipt blob)")
            c.executemany("insert into owed values (?,null)",[("exact",),("maintenance",)])
        maintenance_start=a.send("1.125","A","Surface2",b"M")[2]
        assert maintenance_start==b"M"
        role=role_authority(path/"menus.db",access)
        delivered=a.send("1.25","P","A",role,off=role_lost)[2]
        menu=() if delivered is None else {5:(B,),6:(B,C)}[delivered[0]]
        known=[]
        for i,sender in enumerate(OLD):
            kind=notices[i]
            packet=issued_notice(path/f"prior-{i}.db",kind)
            actual=a.send(("1.375","1.5")[i],sender,"A",packet,off=kind=="lost")[2]
            presence=None
            if actual is not None:
                seq,raw=divmod(actual[0],2)
                if seq==1:presence=bool(raw)
            known.append(presence)
        gate=profile_gate if mode=="projected" else direct_gate
        current=next((r for r in menu if gate(known,report,r)),None)
        new=None
        if current is not None:
            expected=bytes((64+value(report,world),))
            new=a.send("1.75","A",current,expected)[2]
            assert new==expected
            with tx(path/"effects.db") as c:
                c.execute("update owed set receipt=? where duty='exact'",(new,))
        diag=a.send("1.875","A","Surface2",b"D")[2]
        assert diag==b"D"
        with tx(path/"effects.db") as c:
            c.execute("update owed set receipt=? where duty='maintenance'",(maintenance_start+diag,))
        with tx(path/"effects.db") as c:
            assert c.execute("select receipt from owed order by duty").fetchall()==[(new,),(b"MD",)]
        for i in range(2):
            with tx(path/f"prior-{i}.db") as c:
                assert c.execute("select seq,delivered from closed").fetchall()==[(1,int(old[i] is not None))]

        shapes=tuple(((u,v,t,len(bytes.fromhex(m))),f[:2]) for call,f in a.tape
                     for t,u,v,m,_,_ in (call.split(),))
        return tuple(old),current,new,shapes,tuple(a.tape)
    finally:
        a.close()

def main():
    cases=out=alt=fails=0
    for report,loss,notices,access,role_lost in product((X^Y^S,Z), product((False,True),repeat=2),
                           product(("current","lost","stale"),repeat=2), (1,2), (False,True)):
        view=[(Counter(),Counter()),(Counter(),Counter())]
        for world in range(16):
            with TemporaryDirectory() as d:
                p=Path(d)
                a=p/"a"; b=p/"b"; a.mkdir();b.mkdir()
                first=play(a,world,report,loss,notices,access,role_lost,"projected")
                assert first==play(b,world,report,loss,notices,access,role_lost,"direct")
                old,target,new,shape,_=first
                blocking=report!=Z and not any(l and n=="current" for l,n in zip(loss,notices))
                expected=None if role_lost else ((None if access==1 else C) if blocking else B)
                assert target==expected
                s=value(S,world)
                view[s][0][(old,new if target==B else None,shape)]+=1
                view[s][1][(new if target==C else None,shape)]+=1
                cases+=1
                out+=int(new is not None)
                alt+=int(target==C)
                fails+=int(target is None and access==1 and blocking and not role_lost)
        assert view[0]==view[1]
    print(f"{cases} paired native runs: {out} exact deliveries, {alt} authorized fresh-reader deliveries")
    print(f"{fails} histories leave the exact report owed under fixed recipient B")
    print("Every independent diagnostic arrived; old receipts and scoped reader views audited.")
    print("Three reports can reveal together despite every pair being private.")
if __name__=="__main__":main()
