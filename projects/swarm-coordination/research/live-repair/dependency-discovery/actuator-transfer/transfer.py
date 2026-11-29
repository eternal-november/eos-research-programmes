"""Held-in transfer of the exact byte frozen watcher to actuator outcomes."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,sys,json
watch,act,native=map(lambda x:Path(x).resolve(),sys.argv[1:])
assert hashlib.sha1(b"blob %d\0"%len(watch.read_bytes())+watch.read_bytes()).hexdigest()=="95e9ef0cbf93312f2d928b1272e8f19800aaca3f"
assert hashlib.sha1(b"blob %d\0"%len(act.read_bytes())+act.read_bytes()).hexdigest()=="a73bb4492fa5d768a93a5a73bd58515287d8c21b"
sys.path[:0]=[str(watch.parent),str(act.parent)]
sys.argv[:]=[__file__,str(native)]
from footprint import Source,Shared,Factored
from resolution import bind_source,source_init,plant,pending,enact,classify,write,raw
def fixture(root,owner,order,qual,arm):
    assoc=Source(root.with_suffix(".facts"))
    p=root.with_suffix(".act");d=root.with_suffix(".side")
    source_init(p);assert plant(d,"start","side")=="ready"
    assoc.publish(("route/0","initial/0"),("cue/initial/0",["still_live",0,None]))
    w=Shared(assoc) if arm=="context" else Factored(assoc)
    w.read_value(0)
    old=root.with_suffix(".old")
    sub=pending(owner,p,old)
    # The receipt of a separate stopping obligation is not suspended by
    # absence of the primary actuator's current qualification.
    assert plant(d,"apply",0,0,1,0,"direct")[:2]==[0,0]
    if order=="paid_first":enact(sub)
    assert plant(p,"replace",1,3)=="replaced"
    if order!="paid_first":enact(sub)
    if order=="competing":
        assert write(owner,p,1,1,1,"inspection")==[0,1,1,2]
    # Life key uses the committed new authority, never sender alias.
    r=raw(p); key=f"replacement/{r[1]}"
    assoc.publish(("route/0",key))
    assert w.tick()=={0} and w.values[0] is None
    # Distinct earlier published evidence may still exist, but cannot
    # settle a report for the current transfer.
    assoc.publish(("cue/initial/0",["fenced_ready",0,None]))
    assert w.tick()==set()
    if qual=="on_time":
        assoc.publish((f"cue/{key}",classify(p)))
        assert w.tick()=={0}
    if w.values[0] is None:
        verdict="unavailable";result=None
    else:
        supplier,allowed=w.values[0]
        assert supplier==key
        verdict,gen,result=allowed
        if verdict=="fenced_ready":
            # Current native gate is still required at the actual source.
            q=write(owner,p,1,gen,1,"Q");assert q==[0,1,1,2]
            result=q
    if qual=="late":
        assoc.publish((f"cue/{key}",classify(p)))
        assert w.tick()=={0}
    if result is not None:
        assert result==[0,1,1,2]
        assert write(owner,p,2,1,-1,"O")==[0,0,2,3]
    consequences=plant(p,"evaluate")
    assert (len(consequences[1])==3)==(result is not None)
    return verdict,result,consequences

with TemporaryDirectory() as tmp:
    root=Path(tmp);owner=bind_source(root)
    for order,qual in product(("paid_first","retired","competing"),("on_time","late","missing")):
        vals=[fixture(root/f"{order}-{qual}-{a}",owner,order,qual,a) for a in ("context","direct")]
        assert vals[0]==vals[1]
        assert (vals[0][1] is not None)==(order!="competing" and qual=="on_time")
        print(json.dumps([order,qual,*vals[0]]))
    print("18 matched actuating runs with side progress; same frozen observer bytes")
