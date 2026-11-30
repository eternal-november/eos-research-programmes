"""Civil simulated stop and exact receipt after a reporter replacement.

Inconsistent report values are an input fault alphabet, not any deployed
system behavior or change to the native broker's authentication.
"""
from pathlib import Path
from itertools import product
import sqlite3,tempfile,sys
from evidence import decode,direct,envelopes
from wire import Radio,plant

def run(exe,bit,grade,alias,noise,cap,isolated,lost,receipt_route,mode="all"):
    # The ordinary broker's sender name C is not always the original
    # source of the fact; enrollment binds the source domain independently.
    where=(("A",0),("B",0),("A" if alias else "C",1))
    assert any(not noise&~f for f in envelopes(grade,where))
    with tempfile.TemporaryDirectory() as d:
        work=Path(d);device=work/"plant.db"
        dbase=work/"receipt.db"
        n=Radio(exe,cap)
        def connect():return sqlite3.connect(dbase)
        try:
            assert plant(device,"start")=="ready"
            first=plant(device,"apply",0,0,1,int(not bit),"direct")
            observed=first[0]==0
            assert observed==bool(bit)
            with connect() as reg:
                reg.executescript("""
                    CREATE TABLE duties (key PRIMARY KEY, state);
                    INSERT INTO duties VALUES('old','owed'),('side','owed'),('audit','owed'),('late-old','owed');
                    CREATE TABLE enrollment (role PRIMARY KEY, domain, epoch);
                    INSERT INTO enrollment VALUES('A','A',0),('B','B',0),('C','unbound',0);
                    CREATE TABLE received (role PRIMARY KEY, domain, cut, bit);
                    CREATE TABLE elected (role PRIMARY KEY, bit);
                    CREATE TABLE reply (slot PRIMARY KEY, role, bit);
                """)
                for t,s,d,p,job in ((.0625,"Q","Base",b"owed","old"),(.125,"Side","Far",b"side","side")):
                    assert n.send(t,s,d,p)==p
                    reg.execute("UPDATE duties SET state='done' WHERE key=?",(job,))
            def read():
                with connect() as reg:
                    rows={role:((owner,cut),bool(v)) for role,owner,cut,v in
                          reg.execute("SELECT * FROM received")}
                assert all(rows[role][0]==where[i] for i,role in enumerate(("A","B","C")) if role in rows)
                return tuple(rows[s][1] if s in rows else None for s in ("A","B","C"))
            selected=None
            for idx,(sender,t) in enumerate((("A",.25),("B",.375),("C",1.5))):
                with connect() as reg:
                    if idx==2:
                        # Effective replacement changes source lineage without
                        # changing the route's public sender name.
                        reg.execute("UPDATE enrollment SET domain=?,epoch=1 WHERE role='C'",
                                    (where[2][0],))
                    owner,cut=reg.execute("SELECT domain,epoch FROM enrollment WHERE role=?",(sender,)).fetchone()
                if idx==2 and mode!="all":
                    assert n.send(1.25,"J","Base",b"held")==b"held"
                    with connect() as reg:
                        reg.execute("UPDATE duties SET state='done' WHERE key='late-old'")
                    early=read()
                    pre=(direct if mode=="factor-control" else decode)(early,grade,where)
                    if mode!="poll-first":
                        if pre in ("0","1"):
                            selected="idle"
                        elif receipt_route:
                            selected="P"
                        else:
                            selected="C"
                        if selected!="C":continue
                    else:selected="C"
                value=observed^bool(noise&(1<<idx))
                msg=n.send(t,sender,"Private" if isolated and (idx<2 or mode=="all") else "Base",bytes([value]),idx==lost)
                if msg is not None:
                    with connect() as reg:
                        reg.execute("INSERT INTO received VALUES(?,?,?,?)",(sender,owner,cut,bool(msg[0])))
            final=None
            if receipt_route and (mode in ("all","poll-first") or selected=="P"):
                # Explicit independently trusted actuator witness on a
                # qualified late route, not an assertion about actual headers.
                trusted=n.send(1.75,"P","Base",bytes([observed]))
                if trusted is not None:final=str(int(trusted[0]))
            seq=read()
            z=decode(seq,grade,where)
            assert z==direct(seq,grade,where)
            if final is None:final=z
            # Both recovery pulses proceed under independently granted
            # emergency authority. They do not turn an unknown first result
            # into an exact historical receipt at this remote writer.
            assert plant(device,"replace",1,3)=="replaced"
            y=plant(device,"apply",1,1,1,0,"direct")
            x=plant(device,"apply",2,1,-1,0,"direct")
            assert x[:2]==[0,0] and abs(y[2])<=6 and abs(x[2])<=6
            with connect() as reg:
                if final in ("0","1"):
                    actor=("reissue-reviewer","settled-reviewer")[int(final)]
                    reg.execute("INSERT INTO elected VALUES(?,?)",(actor,int(final)))
                for candidate in ("other","reissue-reviewer","settled-reviewer"):
                    q=reg.execute("INSERT OR IGNORE INTO reply SELECT 1,role,bit FROM elected WHERE role=?",
                                  (candidate,))
                    if q.rowcount:reg.execute("UPDATE duties SET state='done' WHERE key='audit'")
                answers=reg.execute("SELECT bit FROM reply").fetchall()
                assert answers==([(bit,)] if final in ("0","1") else [])
                status=dict(reg.execute("SELECT * FROM duties"))
                assert status["old"]==status["side"]=="done"
                assert status["audit"]==("done" if answers else "owed")
                assert status["late-old"]==("owed" if mode=="all" else "done")
            if mode=="all":return (seq,z,final)
            return (seq,z,final,selected,tuple(n.trace))
        finally:n.close()

def main(exe):
    n=0
    for b,grade,alias,cap,isolated in product((0,1),("fixed","mobile"),(False,True),(5,6),(False,True)):
        where=(("A",0),("B",0),("A" if alias else "C",1))
        for f in range(8):
            if not any(not f&~u for u in envelopes(grade,where)):continue
            r=run(exe,b,grade,alias,f,cap,isolated,-1,False)
            if grade=="fixed" and not alias and (cap==6 or isolated):assert r[1:]==(str(b),str(b))
            if cap==5 and not isolated and sum(v is not None for v in r[0])==2:
                assert r[0][1] is None
            n+=1
    a=run(exe,0,"mobile",False,1,6,False,-1,False)
    b=run(exe,1,"mobile",False,6,6,False,-1,False)
    assert a==b==((True,False,False),"unknown","unknown")
    a=run(exe,0,"fixed",True,5,6,False,-1,False)
    b=run(exe,1,"fixed",True,2,6,False,-1,False)
    assert a==b==((True,False,True),"unknown","unknown")
    for b in (0,1):
        q=run(exe,b,"fixed",False,1,5,False,2,True)
        assert q[0]==(not bool(b),None,None) and q[1:]==("unknown",str(b))
        n+=1
    d=0
    for bit,cap,available in product((0,1),(5,6),(False,True)):
        mode="mobile"
        # Correct prefix outside the single faulty early A possibility.
        a=run(exe,bit,mode,False,1,cap,True,-1,available,"late-choice")
        b=run(exe,bit,mode,False,1,cap,True,-1,available,"factor-control")
        # early isolated replies are allowed in this branch; late C must
        # still share with the late owed report for this test.
        assert a==b
        d+=2
    for bit in (0,1):
        f=1
        a=run(exe,bit,"mobile",False,f,5,False,-1,True,"late-choice")
        b=run(exe,bit,"mobile",False,f,5,False,-1,True,"poll-first")
        assert a[2]==str(bit) and a[3]=="P" and b[2]=="unknown"
        d+=2
    print(f"{n+4} joined source effect/report paths; fallback stops and old/side receipts survive")
    print(f"{d} additional live route choices under an owed late native delivery; reserve space for qualified witness rather than polling first")
    print("same per-cut fault count: fixed three-domain lineage settles; moving fault or shared domain can leave exact audit unknown")
    print("one independently trusted delivered actuator bit closes the ambiguity; unobserved physical state is not a free witness")
    print("exact whole-transcript fail-prone-set control agrees; no physical or consensus novelty claim")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
