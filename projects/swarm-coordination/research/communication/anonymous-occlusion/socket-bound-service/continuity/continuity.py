"""A current port is sufficient for one act, not for joining two on one load."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output,Popen,run,PIPE
import os,sqlite3,sys
from radio_io import Radio

HERE=Path(__file__).resolve().parent
def owned(path,cmd,*args):
    with sqlite3.connect(path) as db:
        db.execute("begin immediate")
        if cmd=="init":
            db.execute("create table owner(can_hold int, held int)")
            db.execute("create table receipts(phase int primary key, response text)")
            db.execute("insert into owner values (?,0)",args)
        elif cmd=="install":
            allowed,held=db.execute("select * from owner").fetchone()
            if allowed:
                db.execute("update owner set held=1")
                return 1
            return 0
        elif cmd=="first":
            db.execute("insert into receipts values (1,'first-impulse 1')")
            db.commit()
            os._exit(73)
        elif cmd=="read":
            return db.execute("select response from receipts where phase=1").fetchone()[0]
        else:raise ValueError(cmd)

def method(mode,q,held,recognized,direct):
    assert recognized=="first-impulse 1"
    if mode=="occupancy":return True   # deliberately weaker check
    if mode=="unqualified-measurement":return q==1  # another negative control
    if direct:
        # Same local authority and sensing as the tested method.
        if held:return True
        if mode=="exclusive-measurement":return q==1
        return False
    languages={"qualified-hold":held, "exclusive-measurement":q==1, "opaque":False}
    return held or languages[mode]

def trial(initial,move,mimic,grant,mode,direct=False):
    with TemporaryDirectory() as t:
        d=Path(t)/"actuator"
        cmds=[sys.executable,"-B",str(HERE/"continuity.py"),str(d)]
        owned(d,"init",grant)
        accepted=int(check_output([*cmds,"install"],text=True)) if mode=="qualified-hold" else 0
        p=Popen([HERE/'plant',str(initial),str(move),str(mimic)],text=True,stdin=PIPE,stdout=PIPE)
        r=Radio(5)
        try:
            print(accepted,file=p.stdin,flush=True)
            first=p.stdout.readline().strip()
            assert first=="first-impulse 1"
            sig=run([*cmds,"first"],capture_output=True,text=True)
            assert sig.returncode==73,sig.stderr
            view=p.stdout.readline().split()
            assert view[:2]==["left","right"]
            retry=r.send("1.125","A","J",b"O")
            assert retry[:3]==(1,1,b"O")
            old=check_output([*cmds,"read"],text=True).strip()
            decision=method(mode,int(view[2]),bool(accepted),old,direct)
            print(int(decision),file=p.stdin,flush=True)
            final=tuple(map(int,p.stdout.readline().split()))
            p.stdin.close();assert p.wait(timeout=3)==0
            assert r.send("1.25","Side","Far",b"G")[:3]==(1,1,b"G")
            return accepted,view,old,decision,final,r.tape
        finally:
            if p.poll() is None:p.kill();p.wait()
            p.stdout.close();r.close()

def main():
    steps=0
    for initial,move,mimic,grant,mode in product(range(2),range(2),range(2),range(2),
          ("qualified-hold","exclusive-measurement","opaque","occupancy","unqualified-measurement")):
        if mode=="exclusive-measurement" and mimic:continue # known exclusive source law
        z=trial(initial,move,mimic,grant,mode)
        assert z==trial(initial,move,mimic,grant,mode,True);steps+=2
        hold,view,old,a,last,_=z
        assert last[0]==int(not initial)
        assert (last[0]!=last[1])==bool(move and not hold)
        if mode=="qualified-hold":assert a==bool(grant) and last[-1]==grant
        if mode=="exclusive-measurement":assert last[-1]==a==bool(not move)
        if mode=="opaque":assert not a
        if mode=="occupancy" and move and not mimic:
            assert last[2:4]==(1,1) and not last[-1]
        if mode=="unqualified-measurement" and move and mimic:
            assert view[2]=="1" and a and not last[-1]
    print(steps,"native split-impulse traces with actual receipt-writer exit and exact direct controls")
    print("same current socket can contain a different load; partial momentum and independent diagnostics persist")
    print("qualified hold or exclusive physical read is sufficient; raw magnitude can be mimicked without continuity")
if __name__=="__main__":
    if len(sys.argv)>1:print(owned(*sys.argv[1:]))
    else:main()
