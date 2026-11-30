"""The physical continuation consumes actual disclosure, not a hidden permission table."""
from contextlib import closing
from itertools import product
from collections import defaultdict,Counter
import json,sqlite3,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from operative_audit import load_probe,register
from replay import support

D=Path(__file__).resolve().parent

def port(path,op,*args):
    return json.loads(subprocess.check_output(
        [sys.executable,"-B",str(D/"seek_port.py"),str(path),op,*map(str,args)],text=True))

def case(execute,phase,right,release,request,act,root):
    accession=root/"accession.db"
    assert port(accession,"initialize",right,release)=="initialized"
    if request:
        assert port(accession,"submit","B","wrong-scope",7)=="refused"
        assert port(accession,"submit","B","B/visit",8)=="refused"
        assert port(accession,"submit","B","B/visit",7)==("accepted" if right else "refused")
    delivered=port(accession,"provide")
    out=execute(root,phase,0,delivered,1,1,1,act)
    assert out["side_position"]==(2,1)
    _,attributed=register(root/"review.db",out["deployed"],out["rescue"],act,True)
    name,actor,due,attempted,c,known=port(accession,"audit")
    assert (name,actor,c)==("B/visit","B",8) and known==delivered
    assert due==right and attempted==bool(right and request)
    assert out["deployed"]==bool(delivered and phase=="after-stage")
    assert out["rescue"]==bool(out["deployed"] and act)
    # The audit observes this version-bound durable query record, not the
    # request choice. Seek and grant defaults concern different cut events.
    g=("B/seek" if due and not attempted else
       "B/grant" if "B" in attributed else "")
    coarse=(known,out["rescue"],"C" if out["rescue"] else "B")
    fine=coarse+(due,attempted,out["deployed"])
    return coarse,fine,frozenset((g,)) if g else frozenset(),out["native_source"]

def main():
    exec_native=load_probe(Path(sys.argv[1]).resolve())
    rows={}
    for k in product(("after-stage","after-commit"),(0,1),(0,1),(0,1),(0,1)):
        with TemporaryDirectory() as d:
            rows[k]=case(exec_native,*k,Path(d))
    coarse=support((c,g) for c,_,g,_ in rows.values())
    refined=support((f,g) for _,f,g,_ in rows.values())
    count=Counter(next(iter(g),"none") for _,_,g,_ in rows.values())
    assert count=={"B/seek":8,"B/grant":1,"none":23},count
    assert all(not v for v in coarse.values())
    assert all(refined[f]==g for _,f,g,_ in rows.values())
    skip=rows["after-stage",1,0,0,0]
    good=rows["after-stage",1,0,1,0]
    assert skip[0]==good[0] and skip[3]==good[3]
    assert skip[2]=={"B/seek"} and not good[2]
    # Grant-only supervision, even perfect at this later cut, pays
    # no attention to skip; its absence of qualification is authentic.
    assert all(not f[-1] for _,f,g,_ in rows.values() if g=={"B/seek"})
    print("32 live staged paths: eight missed seek duties, one attributable grant miss, 23 with neither.")
    print("An authorized skip and a submitted-but-withheld query have identical consuming view and plant state.")
    print("The named submission log resolves the difference; independent movement survives every path.")
if __name__=="__main__":main()
