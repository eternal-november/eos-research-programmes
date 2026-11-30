"""Select typed scoped capabilities using two actual owner processes."""
import json,sys
from pathlib import Path
from subprocess import run

def owner(path,op,*args,exitcode=0):
    p=run([sys.executable,"-B",str(Path(__file__).with_name("authority.py")),
             str(path),op,*map(str,args)],capture_output=True,text=True)
    assert p.returncode==exitcode,(p.returncode,p.stderr)
    return None if exitcode else json.loads(p.stdout)

def transition(root,end,proposed,at,transfer,point):
    old,new=root/"old.sqlite",root/"new.sqlite"
    assert owner(old,"old",end)=="ready"
    assert owner(new,"new",transfer)=="ready"
    grant=owner(old,"export")
    assert owner(old,"export")==grant==["Q",0,end]
    assert owner(old,"issue","Q",proposed)=="no authority"
    if transfer!="reset":
        assert owner(new,"import",transfer,json.dumps(["other",0,end]),"normal")=="wrong handoff"
        owner(new,"import",transfer,json.dumps(grant),point,exitcode=83 if point=="before" else 84)
    z_at=owner(new,"issue","Z",proposed)
    z_paid=(z_at==proposed)
    active=owner(new,"issue","Q",proposed)
    if transfer!="reset" and point=="before":
        assert active=="no authority"
        # New scope activation is durably delayed, and the pending issue
        # may not masquerade as an early radio notice.
        active=None
    else:
        assert active== (proposed if transfer=="reset" else max(proposed,end))
    return old,new,grant,active,z_paid

def reconcile(old,new,grant,active,transfer,at):
    if active is not None:
        if transfer!="reset":
            assert owner(new,"import",transfer,json.dumps(grant),"normal")=="replayed import"
            assert owner(new,"import",transfer,json.dumps([*grant[:2],grant[2]-1]),"normal")=="wrong handoff"
        return active
    assert owner(new,"import",transfer,json.dumps(grant),"normal")=="activated"
    t=at+5_000
    if transfer=="global":
        assert owner(new,"issue","Z",t)==t
    q=owner(new,"issue","Q",t)
    assert q==max(grant[2],t)
    return q
