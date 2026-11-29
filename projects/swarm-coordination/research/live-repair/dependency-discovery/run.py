from pathlib import Path
from itertools import product
import subprocess,sys,json,tempfile
from footprint import Source,Shared,Factored,unroll
ART=Path(sys.argv[1]).resolve()
NATIVE=Path(sys.argv[2]).resolve()
sys.argv[:]=[str(Path(__file__).resolve()),str(NATIVE)]
sys.path.insert(0,str(ART))
import side_fixture as s

def put_old(projection):
    projection.publish(("route/0","A/0"),("cue/A/0","old"))

def run_source(base,mode,loss,policy):
    # All mode world selectors stay in the harness. The receiver only
    # learns a turn through incoming indexed facts.
    raw=Source(base.with_suffix(".watch"))
    wh=str(base.with_suffix(".native"))
    native=s.run
    assert native(wh,"init",[])=="ready"
    put_old(raw)
    watcher=(Factored(raw) if policy=="direct" else Shared(raw,policy=="bad"))
    watcher.read_value(0)
    assert watcher.values[0]==("A/0","old")
    assert native(wh,"first",[])=="applied"
    raw.publish(("route/0","A/1"),("cue/A/1","setup"))
    assert watcher.tick()=={0}
    assert watcher.values[0]==("A/1","setup")
    child=subprocess.run([sys.executable,"-B",str(s.WORKER),wh,"crash-entry","setup"],capture_output=True)
    assert child.returncode==82 and not child.stdout
    assert native(wh,"fault",[mode])=="applied"
    # Actual source owns the one recorded blocking move. Current role
    # generation is read from committed supervisor selection. The timing
    # of publishing its qualified port is a declared exogenous fault.
    st,effects,pre=native(wh,"truth",[])
    assert st["grant"]==2 and st["owner"] in (1,2)
    owner=f"B/{st['owner']}/2" # supplier mapping authored at actuation seam
    raw.publish(("route/0",owner))
    if loss!="rejoin":
        migration=watcher.tick()
        assert migration=={0} and watcher.values[0] is None
    assert native(wh,"key",[])==[]
    selected=native(wh,"view",["timely"])
    cue=selected[3]
    assert cue==mode
    # Old issuer gives the opposite indication; this is an old ordinary
    # record, never a certificate to execute under the new role.
    stale="south" if cue=="north" else "north"
    raw.publish(("cue/A/1",stale))
    if loss!="rejoin":assert watcher.tick()==set()
    if loss in ("timely","solve_late","rejoin"):
        raw.publish((f"cue/{owner}",cue))
        assert watcher.tick()==(set() if policy=="bad" and loss!="rejoin" else {0})
    # Readiness models a one-slot computation budget, not runtime timing.
    # The same native action and same life proof remain required.
    good=watcher.values[0] is not None and loss!="solve_late"
    expected=(loss=="rejoin" or (loss=="timely" and policy!="bad"))
    assert good==expected
    if good:
        which=watcher.values[0]
        assert which==(owner,cue)
        first="right" if which[1]=="north" else "left"
    else:first="wait" # safe fallback, old and side monitor distinct
    assert native(wh,"issue",["2",first,"2"])=="applied"
    if loss=="late":
        fresh=native(wh,"view",["timely"])[3];assert fresh==cue
        raw.publish((f"cue/{owner}",fresh))
        assert watcher.tick()==(set() if policy=="bad" else {0})
    assert native(wh,"issue",["3","exit" if good else "wait","2"])=="applied"
    # Source phase-4 authority and named old effect guard remain current.
    cmd=("west" if which[1]=="north" else "east") if good else None
    if good:
        assert native(wh,"issue",["4",cmd,"1"])=="denied"
        assert native(wh,"issue",["4",cmd,"2"])=="applied"
    else:assert native(wh,"issue",["4","wait","2"])=="applied"
    assert native(wh,"issue",["5",cmd if good and native(wh,"key",[])==[] else "wait","2"])=="applied"
    state,effects,records=native(wh,"truth",[])
    receipts={k:(p,json.loads(v)) for k,p,v in records}
    assert set(receipts)==({"S","O","D","D2"} if good else {"D","D2"})
    assert receipts["D2"]==(5,[5,4,3])
    assert native(wh,"key",[])==([5,[st["owner"],2,2]] if good else [])
    return [first,records]

def scale(base,n):
    raw=Source(base)
    raw.publish(*((f"route/{i}",f"A/{i}") for i in range(n)),
                *((f"cue/A/{i}",i) for i in range(n)))
    c,d=Shared(raw),Factored(raw)
    for i in range(n):c.read_value(i);d.read_value(i)
    assert c.values==d.values
    discovery=dict(c.count)
    assert discovery==dict(d.count)
    assert discovery=={'evaluate':n,'read':2*n,'index_add':2*n}
    c.count.clear();d.count.clear();raw.n.clear()
    actions=[
      ([("route/0","B/2")],{0}),
      ([("cue/A/0",81)],set()),
      ([("cue/B/2",42)],{0}),  # creation under previously absent watched key
      ([("cue/B/2",None)],{0}), # revocation reports absence, not any alternate grant
      ([("route/0","C/3"),("cue/C/3",17)],{0}),
    ]
    full_reads=0
    for delta,expected in actions:
        raw.publish(*delta)
        assert c.tick()==d.tick()==expected
        fresh={i:unroll(raw.read,i) for i in range(n)}
        full_reads+=2*n
        assert c.values==d.values==fresh
    assert c.count==d.count
    assert dict(c.count)=={'index_probe':6,'read_edges':4,'evaluate':4,'read':8,'index_del':2,'index_add':2}
    assert dict(raw.n)=={'write_attempt':6,'event_read':12,'floor_read':10}
    assert sum(map(len,c.index.values()))==2*n
    return [n,discovery,dict(c.count),full_reads,2*n]

def retention(base,n):
    raw=Source(base)
    raw.publish(*((f"route/{i}",f"S/{i}") for i in range(n)),
                *((f"cue/S/{i}",i) for i in range(n)))
    c,d=Shared(raw),Factored(raw)
    for i in range(n):c.read_value(i);d.read_value(i)
    # Bounded retention is the result of versioned acknowledgement,
    # not silently discarding some events a client could still consume.
    for era in range(1,33):
        raw.publish(("route/0",f"M/{era}"),
                    (f"cue/M/{era}",era),
                    (f"cue/M/{era-1}",None))
        assert c.tick()==d.tick()=={0}
        assert c.values[0]==d.values[0]==(f"M/{era}",era)
        through=min(c.seq,d.seq)
        raw.compact(through)
        assert raw.latest()==through==raw.floor()
        assert raw.d.execute("select count(*) from events").fetchone()[0]==0
        assert raw.d.execute("select count(*) from facts").fetchone()[0]<=2*n+1
    active=dict(c.count)
    assert active==dict(d.count)
    # Sleeping readers cannot be kept valid merely by dropping their log.
    # They rejoin by removing old positive proofs from use during rescan.
    raw.publish(("cue/M/32",None))
    raw.compact(raw.latest())
    assert c.values[0] is not None and c.seq<raw.floor()
    assert c.tick()==d.tick()==set(range(n))
    assert c.values[0] is None and d.values[0] is None
    # Epoch-keyed affected graph is not inherently sparse. Emit one cue
    # to a new legitimately shared provider and count all consumers.
    raw.publish(*((f"route/{i}","shared/final") for i in range(n)))
    assert c.tick()==d.tick()==set(range(n))
    raw.publish(("cue/shared/final",9))
    assert c.tick()==d.tick()==set(range(n))
    assert set(c.values.values())=={("shared/final",9)}
    return [n,active,raw.n["reclaimed"],n,n]

def suite():
    with tempfile.TemporaryDirectory() as t:
        root=Path(t)
        for pair in product(("north","south"),("timely","late","missing","rejoin","solve_late")):
            a,b,m=(run_source(root/("-".join((*pair,p))),*pair,p) for p in ("context","direct","bad"))
            assert a==b
            assert (m==a)==(pair[1]!="timely")
            print(json.dumps([*pair,a,m]))
        for n in (1,16,128,1024):
            print(json.dumps(scale(root/f"scale-{n}",n)))
        for n in (16,128,1024):
            print(json.dumps(retention(root/f"retained-{n}",n)))
        print("30 physical trace runs; 4 scaled observer pairs; 3 retained 32-handoff families")
if __name__=="__main__":suite()
