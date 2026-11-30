from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import subprocess,sys
from power import *
from study import Radio
from budget import summary,stepwise

ROOT=Path(__file__).resolve().parent
PY=[sys.executable,"-B",str(ROOT/"power.py")]
def management(path,which):
    subprocess.run([*PY,"manage",str(path),which],check=True)
def eval_receipts(c):
    # Rebuild the actual state from effective historical deltas, not gross
    # mechanical work or an energy increment at notification time.
    q=4
    for kind,delta,pre,after in all_rows(c):
        assert q==pre
        q+=delta
        assert q==after
    return q
def eval_full(c):
    # Independent reference: source ledger's current authoritative balance;
    # additionally re-evaluate original offers under the original capacities.
    w=[]
    for kind,offered,cap in c.execute("SELECT kind,offered,cap FROM effects ORDER BY idx"):
        w.append(("debit",-offered) if kind=="tx" else ("credit",offered,cap))
    present=state(c)[0]
    assert summary(tuple(w)).at(4)==stepwise(tuple(w),4)==present
    return present

def trial(when,routing,fail,rebind,impl):
    with TemporaryDirectory() as d:
        p=Path(d)/"power"
        create(p)
        r=Radio();c=None
        mechanical=None;terminal=None
        cut="0.0625" if when=="early" else "0.1875"
        def harvest():
            nonlocal mechanical
            proc=subprocess.Popen([*PY,"meter",str(p),cut,fail],text=True,
                                  stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            mechanical=proc.stdout.readline().strip()
            assert mechanical.startswith("mechanical ")
            if routing=="heat-before":management(p,"heat")
            out,err=proc.communicate("settle\n",timeout=8)
            assert proc.returncode=={"pre":31,"post":32,"normal":0}[fail],err
            assert len(out.splitlines())==int(fail=="normal")
            if routing=="heat-after":management(p,"heat")
        def emit(t,uid,sender,body,off):
            # Serialized integration; a break between the external effect and
            # its journal import is deliberately not modeled as atomic.
            assert state(c)[0]>=len(body)
            row=r.send(t,sender,"B",body,off)
            assert row[0]
            with writer(c):post(c,uid,t,"tx",len(body))
            return row
        try:
            c=db(p)
            with writer(c):post(c,"seed","0","seed",4)
            if routing=="heat-start":management(p,"heat")
            if when=="early":harvest()
            assert emit("0.125","old-2","A",b"o2",True)[:3]==(1,0,None)
            if when=="middle":harvest()
            assert emit("0.25","old-3","A",b"OLD",False)[:3]==(1,1,b"OLD")
            assert r.send("1.5","Side","Far",b"G")[2]==b"G"
            old=tuple(r.tape)
            # Import a persisted receipt against its ORIGINAL route and cut;
            # a later dual read must never re-run the mechanical producer.
            c.close();c=db(p)
            receipt=find(c,"brake-1")
            q=eval_receipts(c) if impl=="effective" else eval_full(c)
            assert q==state(c)[0]
            assert (receipt is None)==(fail=="pre")
            route="wired" if routing in ("wired","heat-after") else "heat"
            assert state(c)[2]==("wired" if routing=="wired" else "heat")
            if receipt is not None:
                assert receipt[4:7]==(1,int(route=="wired"),int(route=="wired" and when=="middle"))
                assert receipt[2]==cut and receipt[11]==route
                # Duplicate old delivery is readback, even after room opens.
                with writer(c):assert post(c,"brake-1",cut,"converter",1)==receipt
                assert state(c)[0]==q
            if rebind=="allow":management(p,"Private")
            if rebind=="withhold":management(p,"none")
            sender=state(c)[4]
            got=emit("2","retry",sender,b"S",False) if q and sender!="none" else None
            assert (got is not None)==(q==1 and rebind!="withhold")
            if got is not None:assert got==(1,1,b"S",1,1)
            # Both facts are reported separately: receipt exists, usable energy.
            terminal=(receipt is not None,None if receipt is None else receipt[6],q,got is not None)
            return mechanical,old,terminal
        finally:
            if c is not None:c.close()
            r.close()

def main():
    tape=set();n=0
    for when,routing,fail,rebind in product(("early","middle"),
          ("wired","heat-start","heat-before","heat-after"),
          ("normal","pre","post"),("stay","allow","withhold")):
        r=trial(when,routing,fail,rebind,"effective")
        assert r==trial(when,routing,fail,rebind,"full")
        tape.add(r[:2]);n+=2
        assert r[2][3]==(when=="middle" and routing in ("wired","heat-after")
                         and fail!="pre" and rebind!="withhold")
        if rebind=="stay":print(when,routing,fail,*r[2])
    assert len(tape)==1
    print(n,"joined source paths. Identical old mechanical and radio tapes.")
if __name__=="__main__":main()
