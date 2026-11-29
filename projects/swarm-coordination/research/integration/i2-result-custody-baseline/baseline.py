"""Execute pinned MOCHA serializers and sync decisions in a headless adapter."""
import ast, enum, hashlib, json, struct, sys, threading
from dataclasses import dataclass
from pathlib import Path
from types import SimpleNamespace as NS

F=Path(sys.argv[1])
manifest=Path(__file__).resolve().with_name("INPUTS.tsv")
trees={}
for line in manifest.read_text().splitlines():
    name,_,_,_,sha=line.split("\t")
    raw=(F/name).read_bytes()
    assert hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==sha
    trees[name]=ast.parse(raw)

def top(name,s):
    return next(n for n in trees[name].body if getattr(n,"name",None)==s)
def load(name,names,g):
    body=[top(name,n) for n in names]
    if name=="hash_comm.py":
        body.insert(0,next(n for n in trees[name].body if isinstance(n,ast.Assign)
                    and isinstance(n.targets[0],ast.Name) and n.targets[0].id=="LENGTH"))
    exec(compile(ast.Module(body=body,type_ignores=[]),name,"exec"),g)
    return NS(**g)

@dataclass(order=True,frozen=True,init=False)
class Time:
    nanoseconds:int
    def __init__(self,*,seconds=0,nanoseconds=0):
        object.__setattr__(self,"nanoseconds",seconds*10**9+nanoseconds)
    def seconds_nanoseconds(self):return divmod(self.nanoseconds,10**9)
rclpy=NS(time=NS(Time=Time))
hc=load("hash_comm.py",["TsHeader"],dict(struct=struct,rclpy=rclpy))
db=load("database.py",["DBMessage","DBwLock"],dict(threading=threading,hash_comm=hc,rclpy=rclpy))
du=load("database_utils.py",["serialize_headers","deserialize_headers","pack_data","unpack_data"],
        dict(HEADER_LENGTH=hc.TsHeader.HEADER_LENGTH,struct=struct,hash_comm=hc,db=db))
sch="synchronize_channel.py"
client_class=top(sch,"RequestHashReply")
client=next(x for x in client_class.body if getattr(x,"name","")=="execute")
server=next(x for n in trees[sch].body if isinstance(n,ast.ClassDef) for x in n.body
            if getattr(x,"name","")=="callback_server")
env=dict(enum=enum,du=du,CODE_LENGTH=5,HEADER_LENGTH=hc.TsHeader.HEADER_LENGTH)
exec(compile(ast.Module(body=[top(sch,"Comm_msgs"),client,server],type_ignores=[]),sch,"exec"),env)
callback=env["callback_server"]
reply=env["execute"]
logger=NS(debug=lambda *a:None,error=lambda *a:None)

def link(src,dst,variant):
    # No collision, clocks and transport are ordinary declared fixtures.
    owner=NS(dbl=src,logger=logger,this_robot="peer",target_robot="dest",
             server_sync_complete_pub=None)
    client=NS(outer=NS(dbl=dst,logger=logger,publishState=lambda *a:None))
    wire=[(b"GHEAD",callback(owner,b"GHEAD"))]
    seen=wire[0][1]
    if variant=="history":
        # Strong existing alternative: explicit all-header advertisement
        # and exact set difference already exposed by the storage API.
        seen=du.serialize_headers(src.get_header_list(filter_latest=False))
        wire[0]=(b"GHEAD",seen)
        needed=dst.headers_not_in_local(du.deserialize_headers(seen),newer=False)
    else:
        user=NS(in_answer=seen)
        status=reply(client,user)
        needed=user.out_hash_list if status=="to_get_data" else []
    for item in needed:
        req=b"GDATA"+item
        result=callback(owner,req)
        wire.append((req,result))
        msg=du.unpack_data(item,result)
        dst.add_modify_data(msg)
    wire.append((b"DENDTdest",callback(owner,b"DENDTdest")))
    return sum(len(a)+len(b) for a,b in wire),len(needed)

def put(x,topic,t,priority,data):
    return x.add_modify_data(db.DBMessage(1,topic,7,priority,Time(seconds=t),data))
def run(variant,changed=False):
    # Service Q is conceptually separate from a newer snapshot S. Exact
    # data is just an authored application payload at this boundary.
    producer,relay,base=(db.DBwLock() for _ in range(3))
    q=b'Q:[0,1,1,2]'
    s=b'S:[0,0,2,3]'
    if variant in ("bundled","carry"):
        qh=put(producer,1,10,2,q+b"|"+s)
        if changed:
            new=b'S:[0,0,2,4]'
            sh=put(producer,1,12,1,(q+b'|' if variant=="carry" else b'')+new)
            if variant=="carry":qh=sh
    else:
        qh=put(producer,2 if variant=="named" else 1,10,2,q)
        sh=put(producer,1,11,1,s)
        if changed:sh=put(producer,1,12,1,b'S:[0,0,2,4]')
    # Normal relay pass with non-colliding, explicit timestamps and credit.
    outward=link(producer,relay,variant)
    onward=link(relay,base,variant)
    bodies={y for h in base.get_header_list() for y in base.find_header(h).data.split(b"|")}
    required=b'S:[0,0,2,4]' if changed else s
    assert required in bodies
    remains=variant in ("history","named","carry") or (variant=="bundled" and not changed)
    assert (q in bodies)==remains
    if variant in ("latest","bundled") and not remains:
        # A packet for the latest value conveys neither whether Q exists
        # nor the result of the earlier effect.
        other,r2,b2=(db.DBwLock() for _ in range(3))
        put(other,1,12 if changed else 11,1,required)
        assert link(other,r2,variant)==outward
        assert link(r2,b2,variant)==onward
        assert b2.get_header_list()==base.get_header_list()==[sh]
    if remains: assert q in base.find_header(qh).data
    return [variant,changed,*outward,*onward,q in bodies]
if __name__=="__main__":
    for mode in ("latest","history","named","bundled","carry"):
        for changed in (False,True):print(json.dumps(run(mode,changed)))
