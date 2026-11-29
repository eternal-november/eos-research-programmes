"""Same source effect guard; explicit origin/result binding at that guard."""
import hashlib, json, os, sqlite3, subprocess, sys, tempfile
from contextlib import closing
from pathlib import Path
from itertools import product
SRC=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(SRC))
from coordinator import plant
from brake import step

def bind_source(root):
    data=(SRC/"plant.py").read_bytes()
    assert hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()=="7e250ea42b4601d75db6a28649ada862632a6cd9"
    text=data.decode("utf8")
    old="    db.execute('insert into effects values (?,?,?,?)',(slot,gen,a,int(erased)))"
    assert text.count(old)==1 and text.count("args[5:]!=['strict']")==1
    # The raw input here stands for an already qualified local port.
    # The two authorized purposes are NOT authenticated by this fixture.
    text=text.replace(old,old+"""
    if slot:
        key=sys.argv[-1]
        db.execute('insert into bound values(?,?,?,?)',
                   (slot,gen,key,json.dumps([*y,t+1])))""")
    text=text.replace("args[5:]!=['strict']","True")
    p=root/"qualified.py"
    p.write_text(text)
    return p
def command(owner,p,slot,gen,action,key):
    return [sys.executable,"-B",str(owner),str(p),"apply",str(slot),str(gen),str(action),"0","direct",key]
def write(owner,p,slot,gen,action,key):
    return json.loads(subprocess.check_output(command(owner,p,slot,gen,action,key),
                      env=os.environ|{"PYTHONPATH":str(SRC)},text=True))
def pending(owner,p,path):
    code="""import sys,os,subprocess
assert sys.stdin.readline()=='run\\n'
r=subprocess.check_output(sys.argv[2:],text=True)
with open(sys.argv[1], "w") as f: f.write(r)
os._exit(87)
"""
    return subprocess.Popen([sys.executable,"-B","-c",code,str(path),*command(owner,p,1,0,1,"Q")],
                   env=os.environ|{"PYTHONPATH":str(SRC)},stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def enact(sub):
    out,_=sub.communicate("run\n")
    assert sub.returncode==87 and not out

def raw(path):
    # Both state version and selected slot origin read in one transaction.
    with closing(sqlite3.connect(path,isolation_level=None)) as d:
        d.execute("begin")
        slot,gen,scope=d.execute("select slot,gen,scope from plant").fetchone()
        r=d.execute("select gen,key,body from bound where slot=1").fetchone()
        d.commit()
    return slot,gen,scope,r

def classify(path):
    slot,gen,scope,r=raw(path)
    if r:
        if r[1]=="Q":return "paid",r[0],json.loads(r[2])
        return "competing_effect",r[0],None
    assert slot==1
    if gen==0:return "still_live",gen,None
    if not scope&2:return "fenced_ungranted",gen,None
    return "fenced_ready",gen,None

def direct(path):
    slot,gen,scope,r=raw(path)
    # Same knowledge, no new producer binding or oracle.
    if slot>1:
        assert r is not None
        return ("paid",r[0],json.loads(r[2])) if r[1]=="Q" else ("competing_effect",r[0],None)
    return ("still_live" if gen==0 else "fenced_ready" if scope&2 else "fenced_ungranted",gen,None)

def fulfill(owner,p,classifier,intervene=None):
    verdict,gen,receipt=classifier(p)
    if verdict=="fenced_ready":
        if intervene:intervene()
        out=write(owner,p,1,gen,1,"Q")
        # If an already eligible other owner wins, the atomic slot guard
        # may deny; only requalifying the actual effect can now name it.
        verdict2,_,receipt2=classifier(p)
        if out!=["denied"]:assert verdict2=="paid" and receipt2==out
        return verdict2,receipt2
    return verdict,receipt

def source_init(p):
    assert plant(p,"start")=="ready"
    assert plant(p,"apply",0,0,0,0,"direct")==[1,1,0,1]
    with closing(sqlite3.connect(p,isolation_level=None)) as d:
        d.execute("create table bound(slot integer primary key,gen int,key text,body text)")
def suite(root):
    owner=bind_source(root)
    rows={}
    for arm,order in product(("context","direct"),("effect-first","retire-first","retry-first","competing","ungranted","compete_at_issue","revoke_at_issue")):
        classifier=classify if arm=="context" else direct
        p=root/f"{arm}-{order}"; diagnostic=p.with_suffix(".side")
        source_init(p)
        assert plant(diagnostic,"start","side")=="ready"
        old=p.with_suffix(".old")
        sub=pending(owner,p,old)
        assert plant(p,"observe")==[1,0,1,1]
        assert fulfill(owner,p,classifier)==("still_live",None)
        # This native, independent work runs unconditionally, before old
        # reply/credit, including in negative histories.
        assert plant(diagnostic,"apply",0,0,1,0,"direct")[:2]==[0,0]
        if order=="effect-first":enact(sub)
        assert plant(p,"replace",1,1 if order=="ungranted" else 3)=="replaced"
        if order=="retire-first":enact(sub)
        if order=="competing":assert write(owner,p,1,1,1,"inspection")==[0,1,1,2]
        if order=="retry-first":
            assert fulfill(owner,p,classifier)==("paid",[0,1,1,2])
            enacted_first=raw(p)
            enact(sub)
            assert raw(p)==enacted_first
        if order in ("competing","ungranted","compete_at_issue","revoke_at_issue"):enact(sub)
        raw_reply=json.loads(old.read_text())
        assert raw_reply==([0,1,1,2] if order=="effect-first" else ["denied"])
        cut=classifier(p)[0]
        def intervene():
            if order=="compete_at_issue":
                assert write(owner,p,1,1,1,"inspection")==[0,1,1,2]
            if order=="revoke_at_issue":
                assert plant(p,"replace",2,1)=="replaced"
        verdict,receipt=fulfill(owner,p,classifier,intervene)
        if order in ("effect-first","retire-first","retry-first"):
            assert verdict=="paid" and receipt==[0,1,1,2]
            assert write(owner,p,2,1,-1,"O")==[0,0,2,3]
            assert classifier(p)[1]==(0 if order=="effect-first" else 1)
            assert fulfill(owner,p,classifier)==(verdict,receipt)
        elif order in ("competing","compete_at_issue"):
            assert verdict=="competing_effect" and receipt is None
        else:
            assert verdict=="fenced_ungranted" and receipt is None
        final=plant(p,"evaluate")
        assert len(final[1])==({"competing":2,"ungranted":1,"compete_at_issue":2,"revoke_at_issue":1}.get(order,3))
        rows[arm,order]=(cut,verdict,receipt,final[0],len(final[1]))
    for order in ("effect-first","retire-first","retry-first","competing","ungranted","compete_at_issue","revoke_at_issue"):
        r=rows["context",order]
        assert r==rows["direct",order]
        print(json.dumps([order,*r]))
    print("14 runs, same-access tie; D finishes without assuming Q completion")

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as d:suite(Path(d))
