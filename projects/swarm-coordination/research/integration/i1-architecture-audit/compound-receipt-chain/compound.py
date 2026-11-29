"""One source history: named RWARE duty, selected radio receipt, live confirmation."""
from collections import Counter
from contextlib import closing
from itertools import product
from pathlib import Path
import json
import sqlite3
import sys
from tempfile import TemporaryDirectory

# Import frozen prior components against supplied pinned paths; none
# infers the later scenario from the generated test table.
a=tuple(map(Path,sys.argv[1:]))
warehouse,bridge,legacy,brake,wire,custody,online,keyed=(p.resolve() for p in a[:8])
entry=sys.argv[:]
sys.path.insert(0,str(keyed))
sys.argv=[__file__,str(warehouse),str(bridge),"live-side"]
import keyed_bridge as k
sys.path.insert(0,str(online))
sys.argv=[__file__,str(legacy),str(brake),str(bridge),str(wire),str(custody)]
import online as live
sys.argv=entry
from reporting import Query,Exact,confirm,init,export,report_status

Q=Query("warehouse.fixture.0","O")
# Closed dictionary for the declared family, agreed by both receivers
# before these episodes. It is sufficient to reconstruct exact results.
codec={(0,2,2):"o",(1,2,2):"w",(2,2,2):"e"}
decode_code={v:k for k,v in codec.items()}
decode_body=lambda s:tuple(json.loads(s))

def open_db(db):
    return closing(sqlite3.connect(db,isolation_level=None))

def install(db):
    with open_db(db) as c:
        init(c,"produce","Q@2",Q)
        c.execute("CREATE TABLE publication(key TEXT PRIMARY KEY)")
        c.execute("INSERT INTO publication VALUES (?)",(Q.key,))
        # The actual immutable RWARE receipt owns the publication within
        # the committing mutation; a late backfill is not used.
        c.execute("""CREATE TRIGGER old_receipt AFTER INSERT ON receipt
             WHEN NEW.subject='O'
             BEGIN INSERT INTO report(key,evidence)
                  SELECT key,NEW.body FROM publication;
             END""")

def staged(path,world):
    side,kind,stopped=world
    assert k.run(path,"init",[])=="ready"
    install(path)
    assert k.run(path,"first",[])=="applied"
    import subprocess
    crash=subprocess.run([sys.executable,"-B",str(k.WORKER),str(path),"crash-entry",kind],
                         capture_output=True)
    assert crash.returncode==82 and not crash.stdout
    # One declared disturbance event executes the native physical block,
    # leads to the source's new grant, and sets primary lost in the paired
    # transport path. The coupling is fixture law, not stock propagation.
    assert k.run(path,"fault",[side])=="applied"
    assert k.run(path,"issue",["2","right" if side=="north" else "left","2"])=="applied"
    assert k.run(path,"issue",["3","exit","2"])=="applied"
    s,_,r=k.truth(path)
    assert s["phase"]==4 and r["D"][0]==2 and r["S"][0]==3
    with open_db(path) as c:
        c.execute("CREATE TABLE local_permit(name PRIMARY KEY,first,last)")
        c.execute("INSERT INTO local_permit VALUES ('recovery',4,5)")
    if stopped:
        assert k.run(path,"stop",[])=="applied"
        s,_,r=k.truth(path)
    return k.KeyedNode(world,(),k.Duties("paid" if "O" in r else "owed","owed"))

def motion(db,node,solver,root,obs,arm):
    w=node.world;b=root
    for remain in (2,1):
        st,_,rc=k.truth(db)
        with open_db(db) as c:
            (lo,hi)=c.execute("SELECT first,last FROM local_permit WHERE name='recovery'").fetchone()
        assert lo<=st["phase"]<=hi
        # Declared local port: requester has its grant and already-paid
        # independent receipts. Earlier geometry and O key stay sealed.
        local=(4,2,rc["D"],rc["S"][0])
        label=(local,len(node.prefix),(st["owner"],st["stopped"]))
        if arm=="common":
            m,b=solver.choose(b,remain,label)
            command=m.effect
        else:
            command={k.W:"west",k.E:"east"}[st["owner"]]
        row=k.apply(db,node,command)
        assert row.admissible
        node=k.KeyedNode(w,(*node.prefix,command),row.credits)
    return node.credits.done

def set_grant(db,x):
    with open_db(db) as c:
        c.execute("BEGIN IMMEDIATE")
        c.execute("DELETE FROM confirm_scope")
        c.execute("INSERT INTO confirm_scope VALUES (?,?)",(x.peer(),Q.key))
        c.commit()

def read_grant(db):
    with open_db(db) as c:
        expose,=c.execute("SELECT peer FROM confirm_scope WHERE key=?",(Q.key,)).fetchone()
    addr,epoch=expose.split("@")
    return live.Authority(addr,int(epoch))

def set_scope(db,paths,t):
    who=read_grant(db)
    with closing(live.open_inbox(paths[who])) as dest:
        item=live.get(dest,Q)
    return live.Prepare(who,item.first if item else None,
                       bool(item and item.recipient=="Q@2" and item.query==Q),t)

def execute(root,world,variant,solver,initial,obs,arm):
    db=root/"plant";node=staged(db,world)
    stopped=bool(k.run(db,"view",["timely"])[-1])
    assert stopped==world[2]
    if stopped:
        assert arm in ("direct","common") # explicit safe refusal at known stop
    else:
        assert motion(db,node,solver,initial,obs,arm)
    s0,l0,r0=k.truth(db)
    coupled=tuple(x for x in l0 if x[1].startswith("fault:"))
    assert len(coupled)==1 and coupled[0][1]=="fault:"+world[0]
    primary_available=not coupled # declared coupling from the actual fault event
    with open_db(db) as c:
        msg=export(c,"produce",Q,decode_body)
        # Publication co-occurs with actual first committed old effect.
        assert (msg is not None)==("O" in r0)
    if msg is not None:
        assert msg.value==r0["O"][1]
        token=codec[msg.value]
    recipient=live.Authority("Q",2);successor=live.Authority("P",3)
    paths={x:root/x.peer() for x in (recipient,successor)}
    set_grant(db,recipient)
    with live.Wire() as w:
        recv=None
        first=None
        first_raw="-"
        g0=True # no report attempt in the early-stop branch
        cb="-"
        attempted_key=None
        if msg is not None:
            # The primary shares the declared blockage disturbance.
            primary=w.event("front",6,"P",token,primary_available)
            assert primary==("-",0,False)
            g0=primary[0]!="-"
            r=w.event("relay",7,"P",token,variant!="relay-lost")
            assert r[0] in ("-",f"P:Q:{token}") and r[1]==0
            first_raw=r[0]
            if r[0]!="-":
                # The real selected callback delivers the result bytes;
                # decode the received body rather than admittance truth.
                parts=r[0].split(":")
                assert parts[:2]==["P","Q"]
                recv=Exact(Q,decode_code[parts[2]])
                with closing(live.open_inbox(paths[recipient])) as store:
                    accepted=live.accept(store,recv,7,"Q@2")
                assert accepted.payload==msg.value
                first=accepted.first
        with open_db(db) as c:
            c.execute("DELETE FROM export_scope")
            assert export(c,"produce",Q,decode_body) is None
        assert w.event("work",8,"R","x"*62)==("R:Base:"+"x"*62,62,False)
        diag=w.event("work",9,"R","d")
        assert diag==("R:Base:d",63,False)
        prepared=set_scope(db,paths,9)
        if prepared.qualified:
            assert w.event("reserve",9)==("room",63,True)
        if variant in ("move","move-empty","revoke-at-commit"):
            # For the last case this transition occurs after arrival.
            if variant!="revoke-at-commit":
                with closing(live.open_inbox(paths[recipient])) as c:
                    old=live.get(c,Q)
                set_grant(db,successor)
                if old is not None and variant!="move-empty":
                    with closing(live.open_inbox(paths[successor])) as c:
                        copied=live.accept(c,Exact(Q,old.payload),old.first,old.recipient)
                    assert copied==old
                paths[recipient].unlink(missing_ok=True)
        scope=set_scope(db,paths,10)
        if arm=="direct":act=live.issue_direct(scope)
        else:act=live.Attempt(scope.authority,scope.cut) if live.choose(scope)=="issue" else None
        cb=w.event("ack",10,act.origin.name,act.token,True)[0] if act else "-"
        effect=live.EffectPort(cb,act,read_grant(db),scope,10)
        selected=live.gate_direct(effect) if arm=="direct" else live.choose(effect)=="confirm"
        if variant=="revoke-at-commit":set_grant(db,successor)
        settled=False
        if selected:
            assert act is not None
            attempted_key=act.origin.peer()
            with closing(live.open_inbox(paths[act.origin])) as q:
                receipt=live.get(q,Q)
            assert receipt and receipt.first==7
            with open_db(db) as c:
                settled=confirm(c,act.origin.peer(),Q,Exact(Q,receipt.payload),decode_body)
    s1,l1,r1=k.truth(db)
    assert (s1,l1,r1)==(s0,l0,r0)
    assert ("D2" in r1)==(not stopped)
    if msg is not None:
        with open_db(db) as c:assert report_status(c,Q)==("confirmed" if settled else "owed")
    # Main positive family and explicit negative boundaries.
    assert settled==(not stopped and variant in ("stay","move"))
    return {"motion_paid":"O" in r1,"side_paid":"D2" in r1,
            "remote_received":recv is not None,"callback":cb,
            "settlement_attempt":selected,"settled":settled,
            "outcome":r1.get("O"),"side_effect":r1.get("D2"),
            "diagnostic":diag[0],"first":first,"first_raw":first_raw,
            "report":recv.value if recv else None,
            "primary_paid":g0 if msg else None,
            "attempted_key":attempted_key,"active_key":read_grant(db).peer(),
            "variant":variant,"history":world}

def main():
    with TemporaryDirectory() as d:
        p=Path(d);training=p/"model";training.mkdir()
        rows,obs,roots=k.native_rows(training)
        live_roots={w:z for w,z in roots.items() if not w[2]}
        b=k.Bridge(k.KeyedGame(rows,obs,0))
        initial=frozenset(k.Atom(x) for x in live_roots.values())
        assert b.rank(initial,2)==2
        sums=Counter();trace=[]
        for i,(side,kind,variant) in enumerate(product(
                k.SIDE,k.TYPE,("stay","move","relay-lost","move-empty","revoke-at-commit","early-stop"))):
            if variant=="early-stop" and kind=="old":continue
            world=(side,kind,variant=="early-stop")
            results=[]
            for arm in ("common","direct"):
                q=p/f"{i}-{arm}";q.mkdir()
                results.append(execute(q,world,variant,b,initial,obs,arm))
            assert results[0]==results[1]
            x=results[0]
            trace.append(x)
            sums["paired"]+=1
            for name in ("motion_paid","side_paid","remote_received","settled"):
                sums[name]+=int(x[name])
        assert sums=={"paired":22,"motion_paid":20,"side_paid":20,"remote_received":16,"settled":8}
        if len(a)>8:Path(a[-1]).write_text(json.dumps(trace)+"\n")
        print(dict(sums))
        print("Actual old receipt drives both selected broker callbacks and durable final credit on one declared history.")
        print("All eight admitted composed histories pay both duties. Safe stops, failed relay, no custody and expired grants stay outside that positive envelope.")
        print("Native motion never repeats after report custody changes; factored direct ties on every case.")
if __name__=="__main__":main()
