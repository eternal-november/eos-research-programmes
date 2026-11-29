"""Matched restart and live separate-actuator replays, plus sparse scaling."""
from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sys
watch,act,native=map(lambda p:Path(p).resolve(),sys.argv[1:])
sys.path[:0]=[str(watch.parent),str(act.parent)]
sys.argv[:]=[__file__,str(native)]
from durable import Indexed, initialize, update, value, image
from resolution import bind_source,source_init,plant,pending,enact,classify,write,raw

HERE=Path(__file__).resolve().parent
ARMS=("sparse","indexed_direct","point","fresh","journal")

def invoke(s,c,mode,where,want):
    p=run([sys.executable,"-B",str(HERE/"durable.py"),str(s),str(c),mode,where],
          env={"PYTHONPATH":str(watch.parent)})
    assert p.returncode==want,(p.returncode,want)

def native_case(root,owner,kind,mode,crash):
    sp=root/"source"; cp=root/"consumer"; pp=root/"actuator"; side=root/"side"
    s=Indexed(sp,True); source_init(pp);assert plant(side,"start","side")=="ready"
    sub=pending(owner,pp,root/"old")
    if kind=="paid": enact(sub)
    assert plant(pp,"replace",1,3)=="replaced"
    if kind!="paid": enact(sub)
    key=f"replacement/{raw(pp)[1]}"
    if kind=="removed":
        s.publish(("route/0",key),(f"cue/{key}",classify(pp)))
    else:
        s.publish(("route/0","old"),("cue/old",["still_live",0,None]))
    for i in range(1,65):
        s.publish((f"route/{i}",f"static/{i}"),(f"cue/static/{i}",["settled",i,None]))
    invoke(sp,cp,"init","65",0)  # observer process is no longer resident
    before=image(cp)
    # Independent duty makes a real stop while no observer is running.
    assert plant(side,"apply",0,0,1,0,"direct")[:2]==[0,0]
    if kind=="removed":
        assert classify(pp)[0]=="fenced_ready"
        assert write(owner,pp,1,1,1,"inspection")==[0,1,1,2]
        s.publish((f"cue/{key}",None))
    else:
        s.publish(("route/0",key))
        s.publish(("cue/old",["fenced_ready",0,None]))
        if kind in ("paid","retired"):s.publish((f"cue/{key}",classify(pp)))
    s.compact(s.latest());assert s.sizes()[1]==0
    if crash!="none":
        invoke(sp,cp,mode,crash,73 if crash=="before" else 74)
        assert (image(cp)==before)==(crash=="before")
    work,cost=update(s,cp,mode)
    assert all(value(cp,i)==[f"static/{i}",["settled",i,None]] for i in range(1,65))
    can=value(cp,0)
    receipt=None
    if can is not None:
        supplier,(verdict,gen,receipt)=can
        assert supplier==key and verdict in ("paid","fenced_ready")
        if verdict=="fenced_ready":receipt=write(owner,pp,1,gen,1,"Q")
        assert receipt==[0,1,1,2]
        assert write(owner,pp,2,1,-1,"O")==[0,0,2,3]
    if kind=="late":
        s.publish((f"cue/{key}",classify(pp)));s.compact(s.latest())
        later,_=update(s,cp,mode)
        assert 0 in later and value(cp,0)[1][0]=="fenced_ready"
        # No retrospective act or credit for the missed cut.
    assert (receipt is not None)==(kind in ("paid","retired"))
    return receipt,plant(pp,"evaluate"),plant(side,"evaluate"),len(work),cost["read"]

def scaled(root,n,compaction,dense=False):
    s=Indexed(root/"source",True)
    for i in range(n):s.publish((f"route/{i}",f"r{i}"),(f"cue/r{i}",i))
    for mode in ARMS:initialize(root/mode,s,n)
    start=s.latest()
    # Repeated equal values are no events; repeated distinct ones coalesce.
    for j in range(12):s.publish(("cue/r0",j+10))
    s.publish(("cue/r0",None),("route/0","new"))  # watch for the missing selected key
    if dense:
        for i in range(1,n):s.publish((f"cue/r{i}",None))
    if compaction=="journal-truncated":s.compact(s.latest())
    if compaction=="fully-expired":
        s.compact(s.latest()); s.forget(s.latest())
    if compaction=="replaced":
        s.d.close()
        s=Indexed(root/"replacement",True)
        # Same logical key and coincident checkpoint number, different source.
        for i in range(n):s.publish((f"route/{i}",f"r{i}"),(f"cue/r{i}",-1))
        assert s.latest()==start
    stats=[]
    imgs=[]
    for mode in ARMS:
        s.n.clear()
        work,cost=update(s,root/mode,mode)
        stats.append([mode,len(work),cost["read"],cost["consumer_id_rows"],cost["consumer_read_edges"],
                      s.n["event_read"],s.n["revision_rows"],s.n["revision_points"],
                      cost["reverse_edges"],cost["consumer_written_edges"],cost["temp_writes"]])
        imgs.append(image(root/mode))
    assert all(v==imgs[0] for v in imgs)
    if compaction=="journal-truncated" and not dense:
        assert [row[1] for row in stats]==[1,1,1,n,n]
        assert stats[0][6:9]==[2,0,2] and stats[2][7]==2*n
    if compaction in ("fully-expired","replaced"):
        assert all(row[1]==n for row in stats)
    if compaction=="journal-truncated" and not dense:
        s.publish(("cue/new",300));s.compact(s.latest())
        for mode in ARMS:
            update(s,root/mode,mode)
            assert value(root/mode,0)==["new",300]
    print(json.dumps(["scale",n,compaction,dense,s.sizes(),stats],separators=(",",":")))

def deletion_control(root):
    s=Indexed(root/"src",True)
    s.publish(("route/0","old"),("cue/old","ready"))
    paths=[root/k for k in ("good","unsafe")]
    for p in paths:initialize(p,s,1)
    s.publish(("cue/old",None))
    s.compact(s.latest())
    update(s,paths[0],"sparse");update(s,paths[1],"unsafe")
    assert value(paths[0],0) is None and value(paths[1],0)==["old","ready"]
    print("Ablation: no negative revision leaves a deleted cue falsely ready; no actuator dispatched.")

with TemporaryDirectory() as tmp:
    root=Path(tmp);owner=bind_source(root)
    for kind,crash in product(("paid","retired","removed","late"),("none","before","after")):
        vals=[]
        for mode in ARMS:
            sub=root/f"{kind}-{crash}-{mode}"; sub.mkdir()
            vals.append(native_case(sub,owner,kind,mode,crash))
        assert all(v[:3]==vals[0][:3] for v in vals)
        print(json.dumps(["native",kind,crash,vals[0][:3],[row[3:] for row in vals]],separators=(",",":")))
    for n,compaction,dense in product((1,16,128,1024),("intact","journal-truncated","fully-expired","replaced"),(False,True)):
        sub=root/f"scale-{n}-{compaction}-{dense}";sub.mkdir()
        scaled(sub,n,compaction,dense)
    sub=root/"ablation";sub.mkdir();deletion_control(sub)
    print("60 native actuating traces, 32 scale sweep cells; all exact arms matched.")
