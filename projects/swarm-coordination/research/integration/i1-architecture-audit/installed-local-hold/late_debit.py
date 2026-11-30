"""Countercontrol for a true early scope on a later shared native ledger."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p/"yard"))
raw=(p/"yard/qualified_trial.py").read_text()
parts=[
 ('def trial(parent,w,bound,crash,policy,complete,control=False):',
  'def trial(parent,w,bound,crash,policy,complete,control=False,load=False):'),
 ('"0",str(dirty),str(int(w.old=="pending-loss"))],',
  'str(int(load)),str(dirty),str(int(w.old=="pending-loss"))],'),
 ('int(far)+4<=w.cap','int(far)+int(load)+4<=w.cap'),
 ('(1,2*expect,1,4*expect,0)','(1,2*expect,1,4*expect,int(load))'),
 ('    return record','    return record,extra,(route,epoch,upto,last)')]
for a,b in parts:
    assert raw.count(a)==1,a
    raw=raw.replace(a,b)
ns={"__name__":"later_receive_probe","__file__":str(p/"yard/qualified_trial.py")}
exec(compile(raw,"qualified_trial.py","exec"),ns)

def scenario(testload,cap):
    with TemporaryDirectory() as d:
        args=Path(d),ns["Config"]("history",3,0,1,cap,3),1,"before"
        return ns["trial"](*args,lambda *v:"propose-2",lambda *x:None,load=testload)

if __name__=="__main__":
    good,newer,roomier=scenario(False,4),scenario(True,4),scenario(True,5)
    assert good==((True,2,3,True,4),0,("Far",1,3,2))
    assert newer==((True,0,0,True,0),1,("Far",1,3,2))
    assert roomier==((True,2,3,True,4),1,("Far",1,3,2))
    print("An interposed real debit invalidates the available capacity without altering the true held authority.")
    print("The native consuming guard preserves that debit and all old work; one more byte of actual capacity restores full service.")
