from itertools import combinations,product
from tempfile import TemporaryDirectory
from contextlib import closing
from pathlib import Path
import subprocess,sqlite3,json,sys,os
from observer import OLD,ROOT,plant
sys.path.insert(0,str(ROOT/"inputs"))
from coordinator import open_db

W=tuple(c for j in range(3) for c in combinations(range(4),j))
def cmd(*xs,rc=0,env=None):
    p=subprocess.run([sys.executable,"-B",*map(str,xs)],capture_output=True,text=True,env=env)
    assert p.returncode==rc,(p.returncode,p.stderr)
    return json.loads(p.stdout) if rc==0 else None

def decode(bit):return [bit,1,1-bit,1]

def arm(root,E,mode):
    root.mkdir()
    p,c,side,shelf=(root/x for x in ("p","coordinator","old-side","shelf"))
    assert plant(p,"start")==plant(side,"start","side")=="ready"
    # Only the supervisor could read #973 history in the strongest comparator.
    with closing(sqlite3.connect(p)) as j,j:
        j.execute("create table history_scope(principal,incarnation,slot,epoch,action)")
        j.execute("insert into history_scope values('reader','A.0',0,0,1)")
    capture=None
    for t,a in enumerate((1,1,-1,-1)):
        if t in (1,2):assert plant(p,"replace",t,3)=="replaced"
        cmd(ROOT/"inputs/coordinator.py",c,p,t,min(t,2),a,int(t in E),"direct",1,rc=73)
        if t==0:
            # Pin actual physical ground truth only for the referee.
            old=plant(p,"evaluate")[0][:4]
            assert old==decode(int(0 in E))
            if mode=="early":
                capture=cmd(ROOT/"result/observer.py",p,shelf,"capture","source-observer","first")
                assert decode(capture)==old
            if mode=="lost":
                env=dict(os.environ,CRASH_BEFORE_STORE="1")
                cmd(ROOT/"result/observer.py",p,shelf,"capture","source-observer","first",rc=69,env=env)
        if t==1:
            assert plant(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    assert plant(side,"observe")[2:]==[0,0]
    now=plant(p,"evaluate")[0]
    with closing(open_db(c)) as j:assert j.execute("select count(*) from replies").fetchone()==(0,)
    if mode in ("early","late","lost"):
        # Source closes access to the reusable physical effect ledger here.
        # This is a selected fence on modeled history visibility, not source
        # corruption or inference that a plant effect did not occur.
        with closing(sqlite3.connect(p)) as j,j:j.execute("delete from effects")
        if mode=="late":
            assert cmd(ROOT/"result/observer.py",p,shelf,"capture","source-observer","first") is None
        bit=cmd(ROOT/"result/observer.py",p,shelf,"read","local-reader",json.dumps(OLD))
        assert cmd(ROOT/"result/observer.py",p,shelf,"read","wrong-reader",json.dumps(OLD)) is None
        other=(*OLD[:4],-1)
        assert cmd(ROOT/"result/observer.py",p,shelf,"read","local-reader",json.dumps(other)) is None
    else:
        bit=cmd(ROOT/"inputs/certificate.py",p,"reader","A.0",0,0,1)
    if bit is not None:assert decode(bit)==old
    return now,bit

def radio(exe,bit,cap=2,loss=(0,)):
    lines=["0 1 D\n"]
    if bit is not None:
        for i,erased in enumerate(loss):lines.append(f"{4+i} {1-erased} {'Y' if bit else 'N'}\n")
    x=subprocess.run([exe,str(cap)],input="".join(lines),capture_output=True,text=True,check=True).stdout.splitlines()
    assert x[0]=="D 1 1"   # old streaming service is not discharged by witness
    out=[row.split()[0] for row in x[1:] if row.split()[0]!="-"]
    assert all(b==("Y" if bit==1 else "N") for b in out)
    return x,out

def main(exe):
    with TemporaryDirectory() as t:
        d=Path(t);table={};done=0
        for E,mode in product(W,("early","historical","late","lost")):
            now,b=arm(d/f"{E}-{mode}",E,mode)
            val=(now[:2]==[0,0],b)
            table[E,mode]=val
            assert (b is not None)==(mode in ("early","historical"))
            _,got=radio(exe,b)
            assert bool(got)==(b is not None)
            done+=int(bool(got))
        assert done==22
        assert all(table[e,"early"]==table[e,"historical"] for e in W)
        assert sum(table[e,"early"][0] for e in W)==9
    # Same native rolling epoch, every failed attempt has native debit.
    assert radio(exe,0,cap=1)[1]==[]
    assert radio(exe,0,cap=2,loss=(1,))[0][-1]=="- 2 1"
    assert radio(exe,0,cap=2,loss=(1,0))[1]==[]
    assert radio(exe,0,cap=3,loss=(1,0))[0][-1]=="N 3 2"
    assert radio(exe,0,cap=3,loss=(0,1))[1]==["N"]
    print("44 native positive/control arms; exact old response 22 times; unrelated diagnostic always delivered")
    print("early one-bit store and authorized native history tie in bytes and final outcome over 11 worlds")
    print("same physical envelope in each arm: 9 terminal stops, 2 non-stops; exact return is not a stop guarantee")
    print("one lost charged attempt needs a third byte of sender capacity to retry in the same window")
if __name__=="__main__":main(sys.argv[1])
