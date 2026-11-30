from tempfile import TemporaryDirectory
from subprocess import run
from pathlib import Path
from itertools import product
import sys,json
from entrant import trace,plan
from native_case import SUPPORT

OWNER=Path(__file__).with_name("closure.py")
def worker(db,op,*args,status=0):
    p=run([sys.executable,"-B",str(OWNER),db,op,*args],text=True,capture_output=True)
    assert p.returncode==status,(p.returncode,p.stderr)
    if status==0:
        return json.loads(p.stdout)

def main():
    for (heading,shelf),point in product(SUPPORT,("before","after","fence-first")):
        with TemporaryDirectory() as tmp:
            db=tmp+"/effects.sqlite"
            def call(op,*args,**kw):return worker(db,op,"old-entry",*args,**kw)
            assert worker(db,"prepare",heading,str(int(shelf)))=="queued"
            if point=="fence-first":
                assert call("fence")=="fenced"
            else:
                call("apply",point,status=83 if point=="before" else 84)
                assert call("fence")==("fenced" if point=="before" else ["unchanged","entered",2])
            outcome,pose,cut=call("read")
            assert (cut, bool(pose), outcome)==(2,point=="after","entered" if point=="after" else "fenced")
            assert call("apply","normal")==["unchanged",outcome,2]
            assert worker(db,"read","unknown")=="wrong occurrence"
            for deadline in (3,5):
                paid,ok=trace(heading,shelf,plan(outcome,deadline), deadline,outcome)
                assert ok==(deadline==5 or outcome=="fenced")
                if pose:
                    assert paid["entrant"]==2 and tuple(pose)==((3,2) if heading=="LEFT" else (1,2))
                assert paid["unrelated"]==9
    print("12 process restart/ordering cases: native commit or fence is immutable; exact closure drives both obligations")
if __name__=="__main__":
    main()
