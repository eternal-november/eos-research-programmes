"""Non-intervening raw-source recorder for two exact #959 adapters."""
from contextlib import closing
from dataclasses import asdict
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json,sqlite3,sys

parent=Path(sys.argv[1]).resolve()
sys.argv[1:]=list(map(str,[parent/"warehouse",parent/"brake",parent/"warehouse/source"]))
sys.path.insert(0,str(parent))
import warehouse as w
import brakes as b
from stack import select,reference

tape=None
def add(kind,*args):
    tape.append([kind,*args])
def snap(path,tables):
    with closing(sqlite3.connect(Path(path).resolve().as_uri()+"?mode=ro",uri=True)) as d:
        return {name:d.execute("select * from "+name+" order by rowid").fetchall() for name in tables}
wt=('lease','motion','receipt','origins')
bt=('plant','effects')
winvoke=w.invoke
wdispatch=w.dispatch
bissue=b.issue
bplant=b.plant
recover=w.recover

def invoke(db,op,*args,**kw):
    prior=snap(db,wt)
    answer=winvoke(db,op,*args,**kw)
    add("warehouse_call",op,args,kw,prior,snap(db,wt),answer)
    return answer
def issue(p,log,t,gen,cmd,erased,kill,arm="core"):
    before=snap(p,bt)
    out=bissue(p,log,t,gen,cmd,erased,kill,arm)
    add("brake_issue",t,gen,cmd,erased,kill,before,snap(p,bt),out)
    return out
def plant(p,op,*args):
    out=bplant(p,op,*args)
    if op in ('observe','replace','apply'):
        add("brake_call",p.name,op,args,out,snap(p,bt))
    return out
def recovery(a,d,side_due,cuts,op):
    add("begin",asdict(d),side_due,cuts)
    # Record delivery to the recovery boundary, not proof-side forecasts.
    # Preserve result and decisions exactly; append only after the same action.
    observe,apply=a.observe,a.apply
    inside=False
    def get():
        ret=observe()
        if not inside:
            add("observe",[],None if ret is None else asdict(ret))
        return ret
    def act(*args):
        nonlocal inside
        inside=True
        try:
            ret=apply(*args)
        finally:
            inside=False
        add("apply",args,None if ret is None else asdict(ret))
        return ret
    a.observe=get
    a.apply=act
    try:
        ans=recover(a,d,side_due,cuts,op)
    finally:
        a.observe,a.apply=observe,apply
    add("return",ans[0],None if ans[1] is None else asdict(ans[1]))
    return ans

def dispatch(*args):
    rows=wdispatch(*args)
    add("frames",args,rows)
    return rows

w.dispatch=dispatch
w.invoke=invoke
b.issue=issue
b.plant=plant
w.recover=b.recover=recovery

def main():
    global tape
    for label,fn,cases in (
        ("warehouse",w.test,[(p,s,False,k) for p,s,k in product(
            (False,True),(False,'early'),('none','before','after'))]),
        ("brake",b.test,[(e,v,False,k,x,3) for e,v,k,x in product(
            (-1,0,1),('fresh','lost'),(False,True),(False,True))]),
    ):
        for case in cases:
            paired={}
            for ctrl in (select,reference):
                tape=[]
                with TemporaryDirectory() as d:
                    out=fn(Path(d),*case,ctrl)
                paired[ctrl.__name__]=out
                print(json.dumps([label,case,ctrl.__name__,tape],separators=(',',':')))
            assert paired["select"]==paired["reference"]
if __name__=="__main__":
    main()
