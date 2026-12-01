"""Probe bounded repeated authority transfers on the same exact native duty."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import sys
from machine import Frame,Resource,Cave,Brake,TERMINAL,LIVE,GRANT,OLD,NEW,ROOT
sys.path.insert(0,str(ROOT/"input"))
from radio_io import Radio

def trial(path,source,perm_lost,old_lost,to,direct):
    r=Radio(6)
    try:
        m=Resource(path,source)
        assert r.send("2.04","B","Far",b"G")[2]==b"G"
        a=m.transfer(NEW,1)
        ag=Frame(GRANT,*m.key,NEW,1)
        assert m.recognize(True,NEW,1)
        assert r.send("3.125","C","J",a.wire(),off=old_lost)[0]==1
        # Handoff back to original actor (or forward to same named operator);
        # the source still retires *epoch 1*, not merely the operator label.
        b=m.transfer(to,2)
        assert not m.recognize(True,NEW,1)
        assert m.issue(61,to) is None
        assert m.issue(61,NEW,a,ag) is None
        assert m.transfer(NEW,1) is None
        assert r.send("4.375","P","J",ag.wire())[2]==ag.wire()
        # Actual late old traffic at the effect recipient remains stale.
        assert m.issue(64,NEW,a,ag) is None
        c=Frame.from_wire(r.send("5.625","C","J",b.wire())[2])
        assert c==b and m.recognize(True,to,2)
        g=Frame(GRANT,*m.key,to,2)
        d=Frame.from_wire(r.send("6.875","P","J",g.wire(),off=perm_lost)[2])
        if direct:
            r0=m.issue(78,to,c,d) if d and (c.who,c.value)==(d.who,d.value) else None
        else:r0=m.issue(78,to,c,d)
        assert (r0 is None)==perm_lost
        e=m.read()
        assert len(e[1])==int(not perm_lost)
        if r0:
            assert r0.kind==TERMINAL
            assert m.transfer(NEW,1)==m.transfer(to,2)==r0  # exact historical action
            assert m.issue(79,to,c,d) is None
        return tuple(r.tape),e
    finally:r.close()

if __name__=="__main__":
    n=0
    for source,perm_lost,old_lost,to in product((Cave(),Brake()),(False,True),(False,True),(OLD,NEW)):
        with TemporaryDirectory() as d:
            p=Path(d)
            assert trial(p/"installed",source,perm_lost,old_lost,to,False)==trial(p/"direct",source,perm_lost,old_lost,to,True)
            n+=1
    print(n,"paired native two-change runs; same name can regain authority only at the new epoch")
    print("Retired live offer and stale recognized role cannot reopen; finished receipt remains readable")
