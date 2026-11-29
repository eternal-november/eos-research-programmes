import json,sqlite3,sys,subprocess,tempfile
from pathlib import Path
from itertools import product
from contextlib import closing
ROOT=Path(sys.argv[1]).resolve()
SRC=ROOT/"inputs"
HERE=Path(__file__).resolve().parent

def process(db,op,*args,crash=False):
    r=subprocess.run([sys.executable,"-B",str(SRC/"worker_keyed.py"),str(db),op,*map(str,args)],
                     text=True,capture_output=True)
    assert r.returncode==(82 if crash else 0),r.stderr
    return None if crash else json.loads(r.stdout)

def run_cmd(p,*parts):
    p.stdin.write(" ".join(map(str,parts))+"\n");p.stdin.flush()
    return p.stdout.readline().strip()

def pack(x):
    t,(a,b,c)=x
    return 1+(((t*10+a)*10+b)*10+c)
def unpack(x):
    x-=1
    return [x//1000,[(x//100)%10,(x//10)%10,x%10]]

def compile_native(folder):
    p=Path(folder)
    f=ROOT/"rifl"
    (p/"source").symlink_to(f/"source",target_is_directory=True)
    subprocess.run([sys.executable,str(f/"extract_server.py")],cwd=p,check=True)
    old=(f/"server.cc").read_text()
    (p/"probe.cc").write_text(old[:old.index("\nint main(")]+"\n"+(HERE/"rendezvous.inc").read_text())
    exe=p/"baseline"
    subprocess.run(["g++","-std=c++17","-Wall","-Wextra","-Werror","-O2",str(p/"probe.cc"),"-o",str(exe)],check=True)
    return exe

def arm(db,side,kind,exe):
    assert process(db,"init")=="ready" and process(db,"first")=="applied"
    process(db,"crash-entry",kind,crash=True)
    assert process(db,"fault",side)=="applied"
    with closing(sqlite3.connect(db)) as cn, cn:
        cn.execute("create table local_permit(name primary key,first,last)")
        cn.execute("insert into local_permit values ('recovery',2,5)")
    v=process(db,"view","timely")
    assert v[:4][3] in ("north","south") and v[0]==2
    cue="2"+v[3][0].upper()
    data=f"1 0 0 P Base {cue}\n2 1 0 P Q {cue}\n3 0 0 Q Base {cue}\n"
    w=subprocess.run([str(SRC/"wire")],input=data,text=True,capture_output=True,check=True)
    assert w.stdout.split()==["-",f"P:Q:{cue}","-"]
    # Match local permit and subject-key access of #972, not hidden evaluator
    # settlements or future outcomes. The durable SQLite effect remains the
    # authoritative store. Hydrate RIFL's selected in-memory result index.
    local_receipt=process(db,"key")
    p=subprocess.Popen([str(exe)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    try:
        assert run_cmd(p,"request",11,1,0)=="0 0"
        if local_receipt:assert run_cmd(p,"finish",11,1,pack(local_receipt))=="ok"
        d,val=map(int,run_cmd(p,"request",11,1,0).split())
        assert d==1
        route=("right","exit") if v[3]=="north" else ("left","exit")
        for tick,move in enumerate(route,2):
            assert process(db,"issue",tick,move,2)=="applied"
        if val:
            assert unpack(val)==local_receipt
            r=local_receipt
        else:
            # The live old-fence/unique (same source) effect guard is a
            # separate premise. In-progress RIFL record itself gives no
            # permission to retry a potentially already committed effect.
            seen=process(db,"view","timely")
            move={1:"west",2:"east"}[seen[4]]
            assert process(db,"issue",4,move,1)=="denied"
            for tick in (4,5):assert process(db,"issue",tick,move,2)=="applied"
            r=process(db,"key");assert r[0]==5
            assert run_cmd(p,"finish",11,1,pack(r))=="ok"
            route+= (move,move)
        replay=run_cmd(p,"request",11,1,0)
        found,n=map(int,replay.split());assert found==1 and unpack(n)==r
        # Wrong lane spell for an unchanged old intent intentionally receives
        # no duplicate. It is only a diagnostic, not a legal effect.
        assert run_cmd(p,"request",22,1,0)=="0 0"
    finally:
        p.stdin.close()
        assert p.wait(timeout=5)==0
    _,_,ledger=process(db,"truth") # evaluator only
    paid={name:(cut,json.loads(body)) for name,cut,body in ledger}
    assert paid["O"]==(r[0],r[1]) and paid["D"][0]==2 and paid["S"][0]==3
    return f"{side} {kind} {list(route)} {r[0]}"

def main():
    # Use the same radio process and compiled source as the original candidate.
    with tempfile.TemporaryDirectory() as t:
        d=Path(t);exe=compile_native(d)
        for side,kind in product(("north","south"),("old","setup")):
            print(arm(d/f"{side}-{kind}",side,kind,exe))
if __name__=="__main__":main()
