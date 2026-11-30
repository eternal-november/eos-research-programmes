from roles import Graph,allowed,verdict,encode,independent_mask, BULK, U
from wire import Radio,plant
import sqlite3,tempfile
from itertools import product
from pathlib import Path
import sys

def run(exe,mode,alt,shape,change,proposal,cap,shared,private,loss,unsafe,splice=False):
    # Independent source snapshot supplies a bound packet, not its full support
    # to the dispatcher. Both capture shapes are qualified against the role graph.
    context=allowed(alt,shape)
    word=encode(mode,private,context)
    with tempfile.TemporaryDirectory() as d:
        root=Path(d); receiver=root/"dispatch.db"; device=root/"plant.db"
        def connect():return sqlite3.connect(receiver)
        n=Radio(exe,cap)
        g=Graph(alt)
        try:
            assert plant(device,"start")=="ready"
            with connect() as reg:
                reg.executescript("""
                  CREATE TABLE captured (wire BLOB);
                  CREATE TABLE duties (job PRIMARY KEY, status);
                  INSERT INTO duties VALUES('old','owed'),('side','owed'),('delegated','owed');
                  CREATE TABLE recognized (seq PRIMARY KEY, actor, op, retired);
                  CREATE TABLE result (before, verdict, actor, effect);
                  CREATE TABLE transfer (actor PRIMARY KEY, step);
                """)
                for t,actor,dst,data,job in [(.0625,"Q","Base",b"owed","old"),(.125,"Side","Far",b"side","side")]:
                    assert n.send(t,actor,dst,data)==data
                    reg.execute("UPDATE duties SET status='done' WHERE job=?",(job,))
                packet=n.send(.25,"P","Base" if shared else "Private",word)
                if packet is not None:reg.execute("INSERT INTO captured VALUES(?)",(packet,))
            assert plant(device,"apply",0,0,1,0,"direct")==[0,1,1,1]
            # The two live actors' reports are only counted after their native
            # callbacks and the pinned role manager evaluates their current powers.
            for seq,t,actor,op in [(1,1.5,"A",0),(2,1.75,"A" if proposal in BULK else "B",proposal)]:
                bytes_=n.send(t,actor,"Base",bytes([op]),loss and seq==2)
                if bytes_ is None:continue
                assert bytes_==bytes([op])
                if not g.actuate(actor,op):continue
                if seq==1 and change:
                    g.change_charter()
                    if splice:g.introduce_alternate()
                with connect() as reg:
                    reg.execute("INSERT INTO recognized VALUES(?,?,?,?)",(seq,actor,op,U^g.active()))
            mask=U^g.active()
            assert mask==independent_mask(g)
            with connect() as reg:
                blob=reg.execute("SELECT wire FROM captured").fetchone()
                out=verdict(mode,blob[0] if blob else None,mask,context)
            use=out=="yes" and not unsafe
            if use:assert not (private&~mask)
            # The ordered fixture binds the observed writer cut; when refused,
            # an independent emergency stop executes, never a delegated receipt.
            assert plant(device,"replace",1,1)=="replaced"
            applied=plant(device,"apply",1,1,-1,0,"direct")
            assert applied==[0,0,2,2]
            with connect() as reg:
                actor="next-owner" if use else "emergency"
                reg.execute("INSERT INTO result VALUES(?,?,?,?)",(mask,out,actor,str(applied)))
                if use:
                    reg.execute("UPDATE duties SET status='done' WHERE job='delegated'")
                    reg.execute("INSERT INTO transfer VALUES(?,?)",("next-owner",2))
                ds=dict(reg.execute("SELECT * FROM duties"))
                assert ds=={"old":"done","side":"done","delegated":"done" if use else "owed"}
                assert reg.execute("SELECT actor FROM transfer").fetchall()==([("next-owner",)] if use else [])
                recognized=tuple(reg.execute("SELECT op,retired FROM recognized ORDER BY seq"))
            return out,use,mask,recognized,tuple(n.trace)
        finally:n.close()

def main(exe):
    count=0
    for alt,shape,change,proposal,cap,shared,support in product(
        (0,1),(0,1),(0,1),(1,4,5),(5,6),(0,1),(1<<4,1<<5)):
        h=run(exe,"hull",alt,shape,change,proposal,cap,shared,support,False,False)
        d=run(exe,"direct",alt,shape,change,proposal,cap,shared,support,False,False)
        f=run(exe,"full",alt,shape,change,proposal,cap,shared,support,False,False)
        assert h==d and f[2:4]==d[2:4]
        assert f[0]=="missing" or (f[0]=="yes")== (not support&~h[2])
        assert (h[0]=="yes" and f[0]!="missing")<= (f[0]=="yes")
        if h[2] in allowed(alt,shape):assert (h[0]=="yes")== (not support&~h[2])
        count+=3
    # Indistinguishable compact archive, role change same, changed legal answer.
    a=run(exe,"hull",0,0,1,4,5,1,1<<4,False,False)
    b=run(exe,"hull",0,0,1,4,5,1,1<<5,False,False)
    assert a==b and a[:3]==("unknown",False,31)
    a=run(exe,"hull",0,1,1,4,5,1,1<<4,False,False)
    b=run(exe,"hull",1,1,1,4,5,1,1<<4,False,False)
    assert a[:3]==("yes",True,31) and b[:3]==("no",False,15)
    assert tuple(r[0] for r in a[3])==tuple(r[0] for r in b[3])==(0,4)
    # Add the alternative edge after capture and the first physical effect.
    # The same archive, two actual retire commands and selector are reused.
    z=run(exe,"hull",0,1,1,4,5,1,1<<4,False,False,True)
    assert z[:3]==("no",False,15)
    assert run(exe,"direct",0,1,1,4,5,1,1<<4,False,False,True)==z
    count+=2
    for loss,unsafe in [(True,False),(False,True)]:
        a=run(exe,"hull",0,1,1,4,5,1,1<<4,loss,unsafe)
        assert a[0]==("no" if loss else "yes") and not a[1]
        count+=1
    print(f"{count} joined native-broker, role-manager and actuator paths")
    print("same delivered leaf deletion, different inherited authority when a second path survives")
    print("the old linked-bundle archive cannot decide the new partial cut; recognizing it is not retrospective evidence")
    print("one byte under the revised envelope preserves qualified delegation at cap 5; exact equally informed enumeration ties")

if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
