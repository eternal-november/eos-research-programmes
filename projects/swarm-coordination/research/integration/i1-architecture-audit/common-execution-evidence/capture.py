"""Observe unchanged #972 from outside the controller. No evaluator facts supplied."""
from collections import defaultdict
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import json
import runpy
import subprocess
import sys

def stable(x):
    return json.dumps(x,sort_keys=True,separators=(",",":"))

def bind(x):
    return sha256(stable(x).encode()).hexdigest()

def capture(root):
    run=subprocess.run
    state={}
    arms={}
    def watch(cmd,*args,**kwargs):
        argv=[str(v) for v in cmd]
        res=run(cmd,*args,**kwargs)
        name=Path(argv[0]).name
        if name=="wire":
            assert res.returncode==0 and state["current"] is not None
            arms[state["current"]].append(["wire",kwargs["input"],res.stdout])
        elif len(argv)>3 and Path(argv[2]).name in ("worker_keyed.py","keyed_effect.py"):
            db=Path(argv[3])
            key=db.name
            arm=arms.setdefault(key,[])
            state["current"]=key
            if Path(argv[2]).name=="worker_keyed.py":
                payload=None if res.returncode!=0 else json.loads(res.stdout)
                arm.append(["worker",argv[4:],res.returncode,payload])
            else:
                payload=json.loads(res.stdout)
                arm.append(["controller",argv[4:],res.returncode,payload])
        return res
    sys.path.insert(0,str(root))
    mem=StringIO()
    subprocess.run=watch
    try:
        with redirect_stdout(mem):runpy.run_path(str(root/"keyed.py"),run_name="__main__")
    finally:
        subprocess.run=run
        sys.path.remove(str(root))
    assert mem.getvalue()==(root/"EXPECTED.txt").read_text()
    assert len(arms)==8
    return arms

if __name__=="__main__":
    print(stable(capture(Path(sys.argv[1]).resolve())))
