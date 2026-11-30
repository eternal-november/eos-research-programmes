from pathlib import Path
from subprocess import run
import json,sys

def call(path,op,*args,code=0):
    r=run([sys.executable,"-B",str(Path(__file__).with_name("queued_authority.py")),
           str(path),op,*map(str,args)],capture_output=True,text=True)
    assert r.returncode==code,(r.returncode,r.stderr)
    return json.loads(r.stdout) if not code else None

def promote(root,e1,e2,at,pending,point):
    a,b=root/"old.db",root/"new.db"
    assert call(a,"init","old",e1)==call(b,"init","new")=="ready"
    requested=e1-500000
    if pending:
        assert call(a,"old-issue",requested)==e1
    ticket=call(a,"export")
    assert ticket[:3]==["Q",0,e1] and bool(ticket[3])==pending
    assert call(a,"old-issue",at)=="fenced"
    assert call(a,"export")==ticket
    call(b,"import",json.dumps(ticket),e2,point,code=83 if point=="before" else 84)
    assert call(b,"side",at-1)=="done"
    registered=call(b,"certificate")
    return a,b,ticket,registered

def complete(b,ticket,e2):
    if call(b,"certificate") is None:
        assert call(b,"import",json.dumps(ticket),e2,"clean")=="imported"
    else:
        assert call(b,"import",json.dumps(ticket),e2,"clean")=="replayed"
    assert call(b,"import",json.dumps(ticket),e2+1,"clean")=="wrong context"
    if ticket[3] is not None:
        req=ticket[3][1]
        assert call(b,"old-replay",req)==ticket[3]
        assert call(b,"old-replay",req+1)=="wrong request"
