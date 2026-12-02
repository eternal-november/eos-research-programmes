
import sys,json
from driver_probe import run
import math
STARTS=[[0,0,0],[.025,.012,0],[0,-.01,.05]]
YAWS={"east":0,"north":math.pi/2}
STEPS=160
def local_move(driver, requested, i):
    return run(driver,YAWS[requested],STARTS[i],STEPS)[-1][:3]
def contact(z,station):
    if z is None:return False
    x,y,yaw=z
    needed=YAWS[station]
    return math.hypot(x-.22,y)<=.04 and abs(math.atan2(math.sin(yaw-needed),math.cos(yaw-needed)))<=.09
request=json.load(sys.stdin)
if request["task"]=="measure":
    print(json.dumps([{"kind":k,"ask":j,"start":i,"pose":local_move(k,j,i)}
        for k in ["position","pose"] for j in YAWS for i in range(len(STARTS))]))
else:
    image=request["image"]; kind=request["kind"]; cases=[]
    for station in request["stations"]:
     for i in range(len(STARTS)):
       pc=image["start"]; last=None; result=[]; sample=False
       while not image["rows"][pc].get("done",False):
        port=image["rows"][pc]["port"]
        if port=="panel:tag":e=station
        elif port in ["robot:east","robot:north"]:last=local_move(kind,port.split(":")[1],i);e="ack"
        elif port=="panel:read":
            sample=contact(last,station);e="sample" if sample else "no-contact"
        else:raise ValueError("unmapped command")
        result.append([port,e])
        pc=image["rows"][pc]["exits"].get(json.dumps([e],separators=(",",":")))
        if pc is None:break
       cases.append({"station":station,"start":i,"trace":result,"sample":sample,"handled":pc is not None})
    print(json.dumps(cases))
