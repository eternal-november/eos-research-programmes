"""Execute compiled observation-only policy against exact separate source and broker."""
from local_family_policy_probe import *

def exercise(H,actual,cut,end,notice=False,block_notice=False,competing=False,require=False):
    k,may=actual
    ma=MAZES[k];radio=Radio(1)
    with TemporaryDirectory() as d:
        db=Path(d)/"private-reservation.sqlite"
        try:
            with sqlite3.connect(db) as c:
                c.executescript("""
                    create table backing(mode integer, retiring integer);
                    create table cleared(actor text primary key);
                    create table receiver(x integer,y integer,epoch integer);
                    insert into receiver values(4,2,0);
                    create table custody(report text primary key, cut integer, era integer);
                    create table panel(cut integer);
                    create table observations(actor text, cut integer, x integer, y integer, signature text);
                    create trigger receiver_permit before update on receiver
                      when not exists(select 1 from cleared where actor='appointment')
                      begin select raise(abort,'protected appointment');end;
                    create trigger panel_valid before insert on panel
                      when not exists(select 1 from custody where cut=new.cut) or exists(select 1 from panel)
                      begin select raise(abort,'not binding');end;""")
                c.execute("insert into backing values(?,?)",actual)
                if may:c.execute("insert into cleared values('appointment')")
            def scan(actor,p,t,stage):
                scene=ma.boxes+((panel(PANEL),) if stage else ())
                obs=tuple(sorted(q for q in nodes if sum(abs(a-b) for a,b in zip(q,p))==1 and not block(p,q,scene,R)))
                with sqlite3.connect(db) as c:
                    c.execute("insert into observations values(?,?,?,?,?)",(actor,t,*p,str(obs)))
                return obs
            # Physical docking uses the receiver's own adjacency and the
            # authoritative local appointment writer, not the sender's solver.
            recv=scan("B",B,0,False)
            b=B
            if F in recv:
                with sqlite3.connect(db) as c:
                    try:c.execute("update receiver set x=?,y=?,epoch=1",F)
                    except sqlite3.IntegrityError:assert not may
                    else:b=F
            assert b==B or not block(B,b,ma.boxes,R)
            assert radio.send(".125","A","J",b"Q")[2]==b"Q"
            if competing:
                assert radio.send("2.1","Side","J",b"G")[2]==b"G"
            # Only an explicit source at the already provisioned contact can
            # transform possible booking state into known state. Silence,
            # including budget exhaustion, never interprets as a release.
            qualifier=None
            if notice:
                with sqlite3.connect(db) as c:
                    held=c.execute("select epoch from receiver").fetchone()[0]
                qualifier=radio.send("2.5","C","J",bytes([held]),block_notice)[2]
            candidates=H if qualifier is None else tuple((j,v) for j,v in H
                if bool(v and F in adj(j,B))==bool(qualifier[0]))
            assert actual in candidates
            plan=family_solve(cut,end,candidates)
            done=plan is not None
            p=A;t=0;stage=False;transfers=[];sight=[]
            while plan:
                assert len(plan)==1
                kind,q,clock,*z=plan[0]
                assert t==clock
                view=scan("J",p,t,stage)
                if kind=="by_local_map":
                    assert p==q
                    sight.append((p,t,view))
                    plan=dict(z[0])[view];continue
                if kind=="walk":
                    assert (q==p or q in view) and q!=b
                    p=q;plan=z[0]
                else:
                    assert not stage and kind=="try" and p==q
                    observed=radio.send(str(t+4.125),"J","B",b"Q",not visible(k,q,b,True))[2]
                    if observed is not None:
                        with sqlite3.connect(db) as c:
                            e=c.execute("select epoch from receiver").fetchone()[0]
                            c.execute("insert into custody values('Q',?,?)",(t+1,e))
                            assert radio.send(str(t+4.5),"B","J",b"K")[2]==b"K"
                            c.execute("insert into panel values(?)",(t+1,))
                        stage=True
                    transfers.append((p,t,stage))
                    plan=z[0] if stage else z[1]
                t+=1
            assert p==A and bool(stage)==done
            with sqlite3.connect(db) as c:
                final=c.execute("select cut,era from custody").fetchall()
                assert final==([(next(t+1 for q,t,ok in transfers if ok),int(b==F))] if done else [])
                assert c.execute("select count(*) from panel").fetchone()[0]==int(done)
                if done:assert final[0][0]<=cut and t<=end
            if not competing:assert radio.send("94","Side","Far",b"G")[2]==b"G"
            if require:assert done
            return done,final,t,tuple(transfers),tuple(sight),qualifier
        finally:radio.close()

def check():
    for h,limit in [((0,1,2),(9,31)),((0,1,2,3),(19,37))]:
        H=tuple((k,True) for k in h)
        rows=[exercise(H,a,*limit,require=True) for a in H]
        assert any(r[4] for r in rows)
        assert max(r[1][0][0] for r in rows)==limit[0]
        assert max(r[2] for r in rows)==limit[1]
    H=((2,False),(2,True))
    for actual in H:
        fast=exercise(H,actual,7,13,notice=True,require=True)
        assert fast[5] is not None
        for paid,fault in [(False,True),(True,False),(False,False)]:
            plan=exercise(H,actual,7,13,notice=paid or fault,block_notice=fault,competing=paid)
            assert not plan[0] and not plan[1] and plan[5] is None
            relaxed=exercise(H,actual,8,14,notice=paid or fault,block_notice=fault,competing=paid,require=True)
            assert len(relaxed[3])==(1 if actual[1] else 2) and relaxed[5] is None
    print("21 pinned native executions: 7 layouts, 14 private or released appointment runs")
    print("runtime branches only on local adjacency and qualified native confirmation; cap-protected older report survives")
if __name__=="__main__":check()
