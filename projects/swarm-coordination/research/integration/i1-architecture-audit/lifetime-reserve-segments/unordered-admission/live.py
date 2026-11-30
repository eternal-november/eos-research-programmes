"""Ordered-bank proof is checked at durable ownership and resource boundary."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import json,os,sqlite3,subprocess,sys
from closure import limits,perms,sim
from reserve_trial import effect
from radio_io import Radio

ROOT=Path(__file__).resolve().parent
BASE=((0,1),(0,2),(1,3))
DEF=(3,2)

def init(db,x,cap,grant,deadline):
    with sqlite3.connect(db) as c:
        c.executescript("""
    create table state(q integer, cap integer);
    create table authority(gen integer, can_hold integer, held integer, deadline integer);
    create table sources(gen integer, second integer);
    create table journal(seq integer primary key, id integer unique, offered integer);
    create table contract(id integer, gen integer, routegen integer, pending text, deferred int);
    """)
        c.execute("insert into state values (?,?)",(x,cap))
        c.execute("insert into authority values (0,?,0,?)",(grant,deadline))
        c.execute("insert into sources values (0,2)")

def change(db,command):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        if command=="withdraw":
            if c.execute("select held from authority").fetchone()[0]:
                return "held"
            c.execute("update authority set gen=gen+1, can_hold=0")
        elif command=="route":
            # Replace the modeled electrical supplier; its previously
            # qualified measured offered amount is no longer usable.
            if c.execute("select count(*) from contract").fetchone()[0]:
                return "held"
            c.execute("update sources set gen=gen+1, second=0")
        else:raise ValueError(command)
        return "changed"

def alter(db,command):
    return subprocess.check_output([sys.executable,"-B",str(ROOT/"live.py"),str(db),command],text=True).strip()

def state(c):
    q,cap=c.execute("select * from state").fetchone()
    gen,can,held,deadline=c.execute("select * from authority").fetchone()
    routegen,second=c.execute("select * from sources").fetchone()
    done=tuple(c.execute("select id,offered from journal order by seq"))
    return (q,cap,gen,can,held,deadline,routegen,second,done)

def problem(s,use_hold):
    q,cap,gen,can,held,dl,routegen,second,done=s
    pending=[i for i in range(4) if all(j!=i for j,_ in done)]
    w=[(2,-2,-2,second)[i] for i in pending]
    native=BASE+((DEF,) if use_hold else ())
    assert all(i not in pending for i,j in native if j not in pending)
    e=tuple((pending.index(i),pending.index(j)) for i,j in native if i in pending and j in pending)
    return pending,w,e

def latest(n,e,j):
    # Reverse reachability: precisely the strict successors must follow j.
    seen={j}
    while True:
        old=len(seen)
        seen.update(v for u,v in e if u in seen)
        if len(seen)==old:return n-len(seen)+1

def verify(s,use_hold,direct):
    q,cap,_,can,_,dl,_,_,done=s
    if use_hold and not can:return False
    ids,w,e=problem(s,use_hold)
    if direct:
        return all(sim(w,o,q,cap) is not None and (2 not in ids or
             len(done)+1+o.index(ids.index(2))<=dl) for o in perms(len(ids),e))
    a,b,_=limits(w,e)[0]
    timely=2 not in ids or len(done)+latest(len(ids),e,ids.index(2))<=dl
    return q>=a and cap>=b and timely

def admit(db,proposal,direct):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        live=state(c)
        if live!=proposal:return None,"stale"
        for hold in (False,True):
            if verify(live,hold,direct):
                remaining=problem(live,hold)[0]
                c.execute("insert into contract values (1,?,?,?,?)",(live[2],live[6],json.dumps(remaining),hold))
                if hold:c.execute("update authority set held=1")
                return hold,"installed"
        return None,"owed"

def apply(conn,i,rf,index,held):
    conn.execute("begin immediate")
    s=state(conn);q,cap,gen,can,lock,dl,rg,second,done=s
    installed=conn.execute("select gen,routegen,pending,deferred from contract").fetchone()
    if not index==1:
        assert installed and installed[1]==rg and i in json.loads(installed[2])
        if held:assert installed[0]==gen
        assert installed[3]==held==lock
        if i==2:assert index<=dl
    assert i not in {j for j,_ in done}
    assert all(a in {j for j,_ in done} for a,b in BASE+((DEF,) if held else ()) if b==i)
    if i in (0,3):
        m=effect()
        assert m==2
        w=m if i==0 or second==2 else 0
    else:
        payload=b"rA" if i==1 else b"rB"
        assert q>=len(payload)
        res=rf.send(str(index/8),"A" if i==1 else "B","J",payload,i==1)
        assert res[:3]==((1,0,None) if i==1 else (1,1,payload))
        w=-len(payload)
    nq=min(cap,q+w)
    assert nq>=0
    conn.execute("update state set q=?",(nq,))
    conn.execute("insert into journal values (?,?,?)",(index,i,w))
    conn.commit()

def scenario(x,cap,grant,dl,mode,which,direct=False):
    with TemporaryDirectory() as td:
        db=Path(td)/"bank.sqlite"
        init(db,x,cap,grant,dl)
        rf=Radio(6)
        try:
            failed=subprocess.run([sys.executable,"-B",str(ROOT/"live.py"),str(db),"old"],
                                  capture_output=True,text=True)
            assert failed.returncode==75,failed.stderr  # real exit after durable old credit
            with sqlite3.connect(db) as c:s=state(c)
            c.close()
            if mode in ("withdraw","route"):assert alter(db,mode)=="changed"
            hold,status=admit(db,s,direct)
            stale=status=="stale"
            if stale:
                with sqlite3.connect(db) as c:s=state(c)
                c.close()
                hold,status=admit(db,s,direct)
            if status=="installed" and mode=="after-hold":assert alter(db,"withdraw")==("held" if hold else "changed")
            if status=="installed":
                ids,w,e=problem(s,hold)
                candidates=list(perms(len(ids),e))
                o=candidates[which%len(candidates)]
                with sqlite3.connect(db) as c:
                    for t,i in enumerate(o,2):apply(c,ids[i],rf,t,hold)
                assert len(o)==3
                c.close()
            assert rf.send("0.75","Side","Far",b"G")[:3]==(1,1,b"G")
            with sqlite3.connect(db) as c:z=state(c)
            c.close()
            pending=tuple(i for i in range(4) if i not in {j for j,_ in z[-1]})
            assert pending==(() if status=="installed" else (1,2,3))
            return status,hold,stale,z,pending,rf.tape
        finally:rf.close()

def checks():
    n=0
    for x,cap,grant,dl,mode,order in product((0,2),(2,4),(0,1),(2,4),
           ("same","withdraw","route","after-hold"),range(3)):
        a=scenario(x,cap,grant,dl,mode,order)
        assert a==scenario(x,cap,grant,dl,mode,order,direct=True)
        n+=2
        assert a[2]==(mode in ("route","withdraw"))
        if cap==2:
            expected=grant and dl==4 and mode in ("same","after-hold")
            assert (a[0]=="installed")==bool(expected)
            if expected:assert a[1] is True
        if cap==4 and x==2 and dl==4:
            assert a[0]=="installed" and a[1] is False
    print(n,"native joined live authorization / deferral / route replacement traces including exact direct")
    print("held deferral makes cap two viable; refusal, earlier deadline or lost offered refill leaves its named jobs owed")
    print("independent native G completes in every arm; older qualified credit is not forgotten")
if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[2]=="old":
        with sqlite3.connect(sys.argv[1]) as conn:apply(conn,0,None,1,False)
        os._exit(75)
    elif len(sys.argv)>1:print(change(*sys.argv[1:]))
    else:checks()
