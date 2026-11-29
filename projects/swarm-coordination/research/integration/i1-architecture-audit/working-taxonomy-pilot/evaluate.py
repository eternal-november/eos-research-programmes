from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json,runpy,sys
from typed import compile_index,evidence,fresh_kind,Fact,abstract_checks
ROOT=Path(sys.argv[1]).resolve()
I,PORTS,LINKS,NEEDS=compile_index(ROOT/"census.tsv")

def scoped(kind,dims,**proofs):
    f=[Fact(p,dims[p],v) for p,v in proofs.items()]
    if kind=="classify":return fresh_kind(NEEDS,dims,f)
    return evidence(NEEDS,kind,dims,f)[0]

def live972(path):
    sys.path[:0]=[str(ROOT/"inputs"),str(ROOT/"prior")]
    import gate,native
    raw=json.loads(Path(path).read_text())
    coarse={}
    for label,items in raw.items():
        basic,fingerprint,atoms,actual=gate.read_case(items,label,native)
        key=sha256(json.dumps(items,sort_keys=True).encode()).hexdigest()
        side,branch=basic
        if label.endswith("-frozen"):coarse[(side,branch)]=fingerprint
        mid,effects,ledger=items[4][3]  # source trace at recovery; not final truth
        old=gate.normalized_receipts(ledger).get("O")
        D={"result":(key,"O","rware",1,"local"),
           "readpower":(key,"O","local",2),
           "historical-effect":(key,"O","rware",1),
           "coverage":(key,"O","rware",1),
           "negative":(key,"O","rware",1),
           "power":(key,mid["owner"],"carrier",mid["grant"],4),
           "footprint":(key,"entry",(4,5)),
           "exclusive":(key,"O","entry",4),
           "delivery":(key,"radio","Base",3),
           "work":(key,"O","forward",actual["O"][0])}
        # Semantics of the known atomic fixture make this recovery table
        # complete for historical O. Never copy that proof to external actuators.
        evidence0={"coverage":"same-transaction effects and keyed table through cut 1"}
        if old:
            evidence0.update(result=str(old),readpower="source-local invocation",**{"historical-effect":"same-run pre-crash keyed effect"})
        else:
            evidence0.update(negative="same-table lookup found no O")
        guess=scoped("classify",D,**evidence0)
        assert guess==("historical" if old else "pending")
        if old:
            assert old==actual["O"] and items[7][3][0]=="historical"
            assert scoped("return-exact",D,**evidence0)==()
            assert "power" in scoped("perform-fresh",D,**evidence0)
        else:
            assert items[7][3][0]=="stale" and actual["O"][0]==5
            assert scoped("classify",D,negative="bare miss",exclusive="current fence")=="unknown"
        assert items[6][2].splitlines()[0::2]==["-","-"]
        assert scoped("count-visible",D,work="actual same-run O") == ("delivery",)
        assert scoped("count-completed",D,delivery="a receipt notification") == ("work",)
    for side in ("north","south"):
        assert coarse[(side,"old")]==coarse[(side,"setup")]
    print("native #972: 8 traces, both matched restart pairs split exact return vs pending; loss is not nonexecution")

def load(path,args):
    saved=list(sys.argv);sys.argv=[str(path),*map(str,args)]
    try:return runpy.run_path(str(path),run_name="typed_adapter")
    finally:sys.argv=saved

def live996(path):
    D=ROOT/"q996";A=load(D/"restart.py",[ROOT/"inputs",D])
    outcomes={k:v for k,v in map(json.loads,Path(path).read_text().splitlines()[:2])}
    got=[]
    with TemporaryDirectory() as u:
        for label in ("present","absent"):
            p=Path(u)/label
            sym=A["launch"](p,label);got.append(sym)
            # A local queue-owner view is distinct from the public restart symptom.
            t,gen,pending=A["call"](p,"qualify","plant-local")
            q,_,old=A["call"](p,"audit")
            assert t==gen==1 and pending==bool(q) and not old
            key=sha256(f"{label}:{sym}".encode()).hexdigest()
            Dims={"released":(key,"Q",0,"shared-cell"),
                  "power":(key,"queue","carrier",gen,2),
                  "footprint":(key,"shared-cell",(1,2))}
            if pending:
                assert q==[["Q","plant-local",0,"released"]]
                assert scoped("resume-with-old-queue",Dims,released=str(q))==("power","footprint")
                # Raw physical targets show both use the same cut and cell.
                same=A["TARGET"]["near"]==A["TARGET"]["queue"]
                assert same; assert outcomes[label]["Q"][0]==2 and outcomes[label]["O"][0]==4
            else:
                assert not q and set(outcomes[label])=={"D","O"}
                assert outcomes[label]["O"][0]==2
    assert got[0]==got[1]
    print("native #996: new scoped read reveals one still-released action; same-slot near recovery must be rescheduled")

def live1030():
    d=ROOT/"q1030"
    A=load(d/"restored.py",[d/"actuator",d/"admin",d/"fence",d/"life"])
    initial=list(sys.argv);sys.argv=[str(d/"restored.py"),*map(str,[d/"actuator",d/"admin",d/"fence",d/"life"])]
    seen=[]
    try:
        with TemporaryDirectory() as u,redirect_stdout(StringIO()) as transcript:
            for paid,later in product((False,True),repeat=2):
                w=Path(u)/f"{paid}-{later}";w.mkdir()
                # Execute the original actuator and archive split/restore scenario,
                # then consume the qualified rows, not its reported decision.
                results=A["fixture"](w,paid,later)[2]
                for tag,(closed,observed,expected) in results.items():
                    k=str(w.name)+str(tag);scope=A["TARGET"]
                    plant,duty,gen,slot,act=scope
                    supplier=(plant,gen,act)
                    idx={"result":(k,duty,supplier,slot,"archive"),"readpower":(k,duty,"archive","after"),
                         "coverage":(k,duty,supplier,slot),"negative":(k,duty,supplier,slot),
                         "historical-effect":(k,duty,supplier,slot)}
                    obs={}
                    if scope in observed:
                        obs.update({"historical-effect":"verified Paid record for the exact effect, no old result body"})
                        assert scoped("return-exact",idx,**obs)==("result","readpower")
                    elif scope in closed:
                        obs.update(coverage="Closed exact scope",negative="qualified absence")
                    else:
                        obs.update(negative="lookup miss without coverage")
                    val=scoped("classify",idx,**obs)
                    names={"settled-no-result":"paid","pending":"absent","unknown":"wait"}
                    assert names[val]==expected
                    seen.append(val)
        old=(d/"EXPECTED.txt").read_text().splitlines()
        assert transcript.getvalue().splitlines()==old[:-1]
    finally:sys.argv=initial
    print("native #1030: 20 restored archive contours;",
          {v:seen.count(v) for v in ("settled-no-result","pending","unknown")})

def main():
    assert all(I[x["id"]]["architecture_status"]=="open" for x in LINKS)
    print(len(I),"original rows unchanged;",len({x["id"] for x in LINKS}),"linked IDs;",len(LINKS),"typed links")
    print(abstract_checks(NEEDS),"exact evidence-scope mutations matched direct conjunction tests")
    live972(sys.argv[2]);live996(sys.argv[3]);live1030()
    print("held-in predictions checked; no architecture disposition or independent acceptance promoted")
if __name__=="__main__":main()
