from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import json,sqlite3,subprocess,sys
from core import Facts,decide,direct
here=Path(__file__).resolve().parent

def call(exe,*args,code=0):
    r=subprocess.run([sys.executable,"-B",str(exe),*map(str,args)],text=True,capture_output=True)
    assert r.returncode==code,(r.stdout,r.stderr)
    return json.loads(r.stdout) if code==0 else None

def trial(root,arm,paid,cancel,delayed,read,incomplete,grant,unknown=False):
    effect,side,worker,backup=(root/x for x in ("effect.db","side.db","worker.db","backup.db"))
    def e(op,*args):return call(here/"effect.py",effect,op,*args)
    def w(op,*args,code=0):return call(here/"controller.py",worker,effect,op,*args,code=code)
    assert e("start")=="ready" and w("init")=="initialized"
    with sqlite3.connect(worker) as j,sqlite3.connect(backup) as b:j.backup(b)
    if paid:w("initial-lost",1,arm,code=73)
    else:w("pre-effect-lost",1,arm,code=73)
    assert e("replace")=="current"
    prepared, r0 = e("view"), e("truth")
    if cancel and not delayed:assert e("cancel",2)=="effective"
    if not read:assert e("retire-read")=="private"
    if incomplete:assert e("incomplete")=="partial coverage"
    if cancel and not delayed:assert e("view")[:5]==prepared[:5]
    # Restore one older SQLite cache that always says the duty is owed.
    if worker.exists():worker.unlink()
    with sqlite3.connect(backup) as b,sqlite3.connect(worker) as j:b.backup(j)
    if cancel and delayed:
        # Two genuinely separate calls: prepared at a live lease,
        # cancellation reaches source before the attempted physical effect.
        assert e("cancel",2)=="effective"
    if unknown:assert e("unknown-duty")=="unqualified"
    assert call(here.parent/"inputs/plant.py",side,"start","side")=="ready"
    moved=call(here.parent/"inputs/plant.py",side,"apply",0,0,1,0,"direct")
    assert moved==[0,0,-1,1]
    actual=w("recover",grant,arm)
    if paid:assert actual==(["historical",[0,0,-1,1]] if read else ["withhold"])
    elif unknown:assert actual==["withhold"]
    elif cancel:assert actual==["canceled"]
    elif incomplete or grant!=2:assert actual==["withhold"]
    else:assert actual==["fresh",[0,0,-1,1]]
    f=e("truth")
    assert len(f[7])==int(paid or actual[0]=="fresh")
    if actual[0]!="fresh":assert f[:5]==r0[:5]
    if actual[0] in ("fresh","historical"):assert f[8]==[0,0,-1,1]
    return (prepared,r0,f,actual,moved)

def main():
    for rec,read,owed,cov,fence,power in product((None,(4,1)),(False,True),
            (False,None,True),(False,True),(False,True),(False,True)):
        x=Facts(rec,read,owed,cov,fence,power)
        assert decide(x)==direct(x)
    results={}
    for key in product((False,True),repeat=6):
        paid,cancel,delayed,read,incomplete,fresh=key
        args=paid,cancel,delayed,read,incomplete,(2 if fresh else 1)
        with TemporaryDirectory() as k, TemporaryDirectory() as j:
            rr=trial(Path(k),"contextual",*args)
            ref=trial(Path(j),"direct",*args)
        assert rr==ref,(key,rr,ref)
        results[key]=rr
    a=results[False,False,False,True,False,True]
    b=results[False,True,False,True,False,True]
    assert a[0]==b[0] and a[1]==b[1] and a[3][0]=="fresh" and b[3][0]=="canceled"
    c=results[True,True,True,True,False,True]
    assert c[3][0]=="historical" and c[2][7]==c[1][7]
    for arm in ("contextual","direct"):
        with TemporaryDirectory() as k:
            z=trial(Path(k),arm,False,False,False,True,False,2,True)
        assert z[0]==a[0] and z[3]==["withhold"] and z[-1]==a[-1]
    print("96 evidence combinations agree with ordinary source-current lifecycle guard")
    print("64 matched process trials: effect and exact result preserved or withheld; every separate stop executes")
    print("same restored assignment, motion and lease: canceled versus still owed determines actual effect")
    print("unknown current duty with covered negative history still cannot authorize a new effect")
    print("effective cancellation does not revoke separately authorized reading of a committed result")
if __name__=="__main__":main()
