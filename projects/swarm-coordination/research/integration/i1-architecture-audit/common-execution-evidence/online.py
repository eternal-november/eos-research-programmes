"""Interleave the exact #972 broker and local worker without sharing future replies."""
from contextlib import redirect_stdout, closing
from io import StringIO
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import runpy
import sqlite3
import subprocess
import sys

def setup(root,db,op,*a,code=0):
    p=subprocess.run([sys.executable,"-B",str(root/"worker_keyed.py"),str(db),op,*a],
                     text=True,capture_output=True,check=False)
    assert p.returncode==code,p.stderr
    if code==0:return json.loads(p.stdout)
    assert not p.stdout

def run_one(root,db,side,kind,control):
    from worker_keyed import run
    import worker_keyed
    assert setup(root,db,"init")=="ready"
    assert setup(root,db,"first")=="applied"
    setup(root,db,"crash-entry",kind,code=82)
    assert setup(root,db,"fault",side)=="applied"
    if control!="unpermitted":
        with closing(sqlite3.connect(db)) as cx,cx:
            cx.execute("create table local_permit(name primary key,first,last)")
            cx.execute("insert into local_permit values ('recovery',2,5)")
    else:
        with closing(sqlite3.connect(db)) as cx,cx:
            cx.execute("create table local_permit(name primary key,first,last)")
    cue="2"+setup(root,db,"view","timely")[3][0].upper()
    events=[]
    def send(proc,line):
        proc.stdin.write(line+"\n")
        proc.stdin.flush()
        got=proc.stdout.readline().strip()
        assert got
        events.append(("wire",line,got))
        return got
    with subprocess.Popen([str(root/"wire")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as wire:
        assert send(wire,"2 0 0 P Base "+cue)=="-"
        assert send(wire,"3 1 0 P Q "+cue)=="P:Q:"+cue
        def instrument(p,op,args):
            ret=run(p,op,args)
            if op=="issue" and ret=="applied":
                events.append(("effect",*args))
                if args[0]=="2":
                    assert send(wire,"4 0 0 Q Base "+cue)=="-"
            return ret
        policy="direct" if control=="direct" else "frozen"
        out=StringIO()
        worker_keyed.run=instrument
        argv=sys.argv
        try:
            sys.argv=[str(root/"keyed_effect.py"),str(db),policy,"current"]
            with redirect_stdout(out):runpy.run_path(sys.argv[0],run_name="__main__")
        finally:
            sys.argv=argv
            worker_keyed.run=run
            wire.stdin.close()
        assert wire.wait()==0
    assert [v[0] for v in events[:5]]==["wire","wire","effect","wire","effect"]
    assert events[2][1]=="2" and events[4][1]=="3"
    assert [e[2] for e in events if e[0]=="wire"]==["-","P:Q:"+cue,"-"]
    steps,payment=json.loads(out.getvalue())
    paid={k:(t,json.loads(v)) for k,t,v in payment}
    phase,log,actual=run(db,"truth",[])
    assert payment==list(map(list,actual))
    assert paid["D"]==(2,[5,4,4])
    if control=="unpermitted":
        assert steps==[] and "S" not in paid
        assert ("O" in paid)==(kind=="old")
    else:
        assert paid["S"][0]==3
        assert paid["O"]==( (1,[0,2,2]) if kind=="old" else (5,[1 if side=="north" else 2,2,2]) )
        assert phase["work"]==7
    return steps,paid,events

if __name__=="__main__":
    root=Path(sys.argv[1]).resolve()
    sys.path.insert(0,str(root))
    with TemporaryDirectory() as t:
        for s,k in product(("north","south"),("old","setup")):
            arms=[run_one(root,Path(t)/f"{s}-{k}-{arm}",s,k,arm)
                  for arm in ("frozen","direct","unpermitted")]
            assert arms[0]==arms[1]
    print("4 matched and 4 withheld-local-permission controls on a live interleaved broker")
