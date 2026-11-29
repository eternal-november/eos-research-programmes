"""Pinned separate actuator, plus explicitly scoped effect-owner wrapper."""
import hashlib, json, os, sqlite3, subprocess, sys, tempfile
from pathlib import Path
from contextlib import closing
from itertools import product

SRC=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(SRC))
from coordinator import plant,open_db
from brake import step
from plant import connect

def db(root):
    d=sqlite3.connect(root/"intent",isolation_level=None)
    d.execute("pragma synchronous=full")
    return d

def init(root):
    root.mkdir()
    with closing(db(root)) as d:
        d.executescript("""
        CREATE TABLE q(id TEXT PRIMARY KEY, scope TEXT, at INT);
        CREATE TABLE intent(slot INTEGER PRIMARY KEY, gen INT, command INT, key TEXT, erased INT);
        CREATE TABLE completion(slot INTEGER PRIMARY KEY, key TEXT UNIQUE, body TEXT);
        """)
    assert plant(root/"main","start")=="ready"
    assert plant(root/"side","start","side")=="ready"
    assert plant(root/"main","apply",0,0,0,0,"direct")==[1,1,0,1]
    with closing(open_db(root/"coordinator")) as d:
        d.execute("create table duties(key text primary key)")
        d.execute("insert into duties values('O')")

def native(p):
    # Qualified owner-side interface to the selected downstream ledger;
    # verifies exact actuator slot, actual current native authority, and
    # the logged retained action. It is not a coordinator observation.
    with closing(connect(p)) as d:
        s=tuple(d.execute("select p,f,g,slot,gen,scope from plant").fetchone())
        e=tuple(tuple(row) for row in d.execute("select * from effects order by slot"))
    x=(1,1,0)
    out={}
    for slot,g,a,erased in e:
        assert slot==len(out)
        x=step(x,a,erased,True)
        out[slot]=(*x,slot+1)
    assert (*x,len(out))==s[:4]
    return s,e,out

def initiate(root,queued):
    with closing(db(root)) as d:
        if queued:d.execute("insert into q values('Q','leader-source-release',1)")
    os._exit(71)

def wrapper(root,slot,phase,arm):
    p=root/"main"
    with closing(db(root)) as d:
        d.execute("begin immediate")
        st,e,xs=native(p)
        seen=d.execute("select gen,command,key,erased from intent where slot=?",(slot,)).fetchone()
        if seen is None:
            assert st[3]==slot and st[4]==1
            if slot==1:
                q=d.execute("select scope,at from q where id='Q'").fetchone()
                assert q in (None,("leader-source-release",1))
                # The capability can be carried as a local resolution or
                # passed to a direct scheduler; no queue record is sent
                # to the restarted coordinator in either policy.
                key=("Q" if q else "O:prefix") if arm=="local" else {
                    False:"O:prefix",True:"Q"}[bool(q)]
                data=(1,1,key,0)
            else:
                assert slot==2 and st[:2]==(0,1) and abs(st[2])<=1
                data=(1,-1,"O",0)
            d.execute("insert into intent values(?,?,?,?,?)",(slot,*data))
        else:data=seen
        d.commit()
        gen,command,key,erased=data
        if phase=="intent":os._exit(72)
        # Only this wrapper can issue pulses in the positive envelope.
        # The two transactions are deliberately not coupled.
        st,e,xs=native(p)
        if st[3]==slot:
            assert plant(p,"apply",slot,gen,command,erased,"direct")!=["denied"]
        if phase=="effect":os._exit(73)
        st,e,xs=native(p)
        assert e[slot]==(slot,gen,command,erased)
        body=xs[slot]
        if key=="O":assert body[:2]==(0,0)
        d.execute("insert or ignore into completion values(?,?,?)",(slot,key,json.dumps(body)))
        assert tuple(d.execute("select key,body from completion where slot=?",(slot,)).fetchone())==(key,json.dumps(body))
        return [key,*body]

def spawn(root,*a,code=0):
    r=subprocess.run([sys.executable,"-B",str(Path(__file__).resolve()),str(SRC),str(root),*map(str,a)],
                     capture_output=True,text=True)
    assert r.returncode==code,(r.returncode,r.stderr)
    if code:
        assert r.stdout==""
        return [code,""]
    return json.loads(r.stdout)

def rebind(root,queued):
    init(root)
    pre=spawn(root,"crash",int(queued),code=71)
    assert plant(root/"main","replace",1,3)=="replaced"
    assert plant(root/"main","apply",1,0,1,0,"direct")==["denied"]
    # At restart, no queue, intent, or exact effects are readable from the
    # coordinator journal; the public plant view is deliberately weaker.
    with closing(open_db(root/"coordinator")) as d:
        local=tuple(tuple(d.execute(f"select * from {t}")) for t in ("duties","sent","replies"))
    return (pre,local,plant(root/"main","observe"))

def provenance_variant(home,root,writer):
    # Declared adapter change against the pinned source, not a stock
    # claim. Keep native transition and guards unchanged. Bind writer-
    # qualified purpose in the same actuator transaction as the effect.
    source=(SRC/"plant.py").read_bytes()
    assert hashlib.sha1(f"blob {len(source)}\0".encode()+source).hexdigest()=="7e250ea42b4601d75db6a28649ada862632a6cd9"
    text=source.decode()
    p=root/"main"
    with closing(connect(p)) as d:
        d.execute("create table provenance(slot integer primary key, binding text)")
    old="    db.execute('insert into effects values (?,?,?,?)',(slot,gen,a,int(erased)))"
    assert text.count(old)==1
    text=text.replace(old,old+"\n    db.execute('insert into provenance values(?,?)',(slot,sys.argv[-1]))")
    exe=home/"qualified_plant.py"
    exe.write_text(text)
    env=os.environ | {"PYTHONPATH":str(SRC)}
    # Distinct channels already qualified by the authored fixture;
    # argv is only a simulator representation of that provenance.
    binding={"bound":"owner:Q","other":"other:inspection"}[writer]
    out=subprocess.check_output([sys.executable,"-B",str(exe),str(p),"apply","1","1","1","0","direct",binding],
                                env=env,text=True)
    assert json.loads(out)==[0,1,1,2]
    st,e,res=native(p)
    assert e[1]==(1,1,1,0)
    with closing(connect(p)) as d:
        ack=d.execute("select binding from provenance where slot=1").fetchone()
    return res[1] if ack==("owner:Q",) else None


def suite():
    with tempfile.TemporaryDirectory() as t:
        home=Path(t)
        res={}
        for q,stage,arm in product((0,1),("intent","effect"),("local","direct")):
            r=home/f"{q}-{stage}-{arm}"
            symptom=rebind(r,q)
            spawn(r,"dispatch",1,stage,arm,code={"intent":72,"effect":73}[stage])
            assert plant(r/"side","apply",0,0,1,0,"direct")[:2]==[0,0]
            with closing(db(r)) as d:assert d.execute("select count(*) from completion").fetchone()==(0,)
            assert plant(r/"main","observe")[0]==(1 if stage=="intent" else 2)
            old=spawn(r,"dispatch",1,"none",arm)
            assert old==[("Q" if q else "O:prefix"),0,1,1,2]
            assert spawn(r,"dispatch",1,"none",arm)==old
            new=spawn(r,"dispatch",2,"none",arm)
            assert new==["O",0,0,2,3]
            assert plant(r/"main","apply",1,1,1,0,"direct")==["denied"]
            _,effects,image=native(r/"main")
            assert effects==((0,0,0,0),(1,1,1,0),(2,1,-1,0))
            assert all(abs(x[2])<=2 for x in image.values())
            res[q,stage,arm]=(symptom,old,new,effects)
        assert len({json.dumps(x[0]) for x in res.values()})==1
        assert len({x[-1] for x in res.values()})==1
        for q in (0,1):
            assert len({json.dumps(x[1:]) for (k,*_),x in res.items() if k==q})==1
        negative=[]
        for writer in ("bound","other"):
            r=home/writer
            rebind(r,True)
            if writer=="bound":
                spawn(r,"dispatch",1,"effect","local",code=73)
            else:
                spawn(r,"dispatch",1,"intent","local",code=72)
                # This alternative lawful path is permitted by the raw
                # selected actuator, but outside the single-writer fixture.
                # It has the same native tuple and is not fulfilment of Q.
                assert plant(r/"main","apply",1,1,1,0,"direct")==[0,1,1,2]
            with closing(db(r)) as d:
                ledger=list(d.execute("select * from intent"))
                assert d.execute("select count(*) from completion").fetchone()==(0,)
            projection=(native(r/"main"),ledger,plant(r/"main","observe"))
            claimed=spawn(r,"dispatch",1,"none","local")
            negative.append((projection,claimed))
        assert negative[0]==negative[1]
        receipts=[]
        for writer in ("bound","other"):
            r=home/("qualified-"+writer)
            rebind(r,True)
            spawn(r,"dispatch",1,"intent","local",code=72)
            receipts.append(provenance_variant(home,r,writer))
        assert receipts==[(0,1,1,2),None]
        print("8 positive separate-actuator restart cases: exact same native pulse at first slot, named effect conditional on lawful pending Q")
        print("Both crash cuts reconciled; no duplicate native effect; independent stop completes while old reply is missing")
        print("2 negative comparison cases: same raw ledger and local intent, different effect provenance when independent writer is allowed")
        print("Actuator-side purpose binding distinguishes both alternatives without altering the native motion")
        print(json.dumps([res[0,"intent","local"][1],res[1,"intent","local"][1],res[1,"intent","local"][2]]))

if __name__=="__main__":
    if len(sys.argv)==2:suite()
    else:
        root,cmd,*a=sys.argv[2:]
        if cmd=="crash":initiate(Path(root),bool(int(a[0])))
        elif cmd=="dispatch":print(json.dumps(wrapper(Path(root),int(a[0]),*a[1:])))
        else:raise ValueError(cmd)
