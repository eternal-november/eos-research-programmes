"""Audit actual motion, wire, and independently committed outcomes together."""
from closed_return import *
from copy import deepcopy

class TapePort(ClosedReturn):
    def __init__(self,*args):super().__init__(*args);self.wire=None
    def administer(self,a,r,p,b,phase,cust,db):
        super().administer(a,r,p,b,phase,cust,db)
        if self.stage=="graded":
            self.wire=tuple(r.tape)
            with sqlite3.connect(db) as c:
                self.interior={k:c.execute(f"select * from {k}").fetchall()
                               for k in ("old_work","handoff","panel")}
            with sqlite3.connect(self.actor) as c:
                self.surface={k:c.execute(f"select * from {k}").fetchall()
                              for k in ("safe_stage","grant_notice","relay_received","send_grant",
                                        "delivered","old_history","survey_close","terminal")}
    def record(self):
        knots=[(t,p,b,post) for t,p,b,post,_,_ in self.tape]
        return {"wire":self.wire,"motion":knots,"inside":self.interior,"outside":self.surface}

class Bad(ValueError):pass
def need(x,label):
    if not x:raise Bad(label)
def native(wire):
    # Independently restart the pinned broker and reproduce debits/callbacks.
    a=Radio(1);hits=[]
    try:
        for row,expected in wire:
            t,u,v,p,lost,target=row.split()
            observed=a.send(t,u,v,bytes.fromhex(p),bool(int(lost)),target)
            need(expected==observed,"native row differs")
            if observed[2] is not None:hits.append((Q(t),u,v,observed[2]))
    finally:a.close()
    return hits
def audit(tape,held):
    src=tape["inside"];w=tape["outside"];m=tape["motion"]
    hits=native(tape["wire"])
    need(src["old_work"]==[("G",)] and len(src["panel"])==len(src["handoff"])==1,
         "interior obligations absent or duplicated")
    tick,serial=src["handoff"][0];token=bytes([17+serial])
    need(src["panel"]==[(tick,)] and tick<=8,"panel/custody cut")
    need(any((u,v,b)==("B","Far",b"G") and t==Q("3.25") for t,u,v,b in hits),"diagnostic was not delivered")
    need([(t,b) for t,u,v,b in hits if (u,v)==("J","B")]==[(tick+Q("4.125"),b"Q")],
         "wrong report source")
    need([(t,b) for t,u,v,b in hits if (u,v)==("B","J")]==[(tick+Q("4.5"),token)],
         "historical receipt source mismatch")
    need(m[0][:2]==(0,A) and all(b in (B,F) for _,_,b,_ in m),"physical anchor")
    _,contact,dock,_=m[tick]
    need(visible(2,contact,dock,True),"binding is not at a qualified contact")
    need(not block(m[2][2],(4,3),MAZES[2].boxes,Q(0)) and (4,3) in vis(2,m[2][2]),
         "diagnostic lacks physical contact")
    for i,(t,p,b,post) in enumerate(m):
        need(t==i and p!=b and p!=(4,3),"invalid physical state")
        need(post==(t>tick),"native binding does not support claimed phase")
        if not i:continue
        _,q,oldb,before=m[i-1]
        scene=MAZES[2].boxes+((panel(PANEL),) if before else ())
        dist=sum(abs(x-y) for x,y in zip(p,q))
        need(dist<=1 and (p==q or not block(q,p,scene,R)),"unsafe physical motion")
        need(oldb==b or i==2 and oldb==B and b==F and not block(B,F,MAZES[2].boxes,R),
             "receiver changed outside admitted cut")
    need(int(m[-1][2]==F)==serial,"wrong receiver binding provenance")
    od=w["delivered"];history=w["old_history"];effect=w["survey_close"]
    stop=bool(w["safe_stage"]);p=m[-1][1]
    need((p==REFUGE if stop else p==A),"missing actual shelter/refuge")
    valid=None
    if stop:
        need(len(w["safe_stage"])==1 and w["safe_stage"][0][:2]==REFUGE,"bad refuge witness")
        when=w["safe_stage"][0][2]
        need(m[when][1:2]==(REFUGE,) and when-1<=14,"bad refuge time")
        changes=[b for t,u,v,b in hits if (u,v)==("C","P")]
        reports=[b for t,u,v,b in hits if (u,v)==("J","P")]
        need(changes in ([],[b"L"]) and reports in ([],[token]),"wrong relay prerequisites")
        need(w["relay_received"]==([(17+serial,)] if reports else []) and
             w["grant_notice"]==([("P",1)] if changes else []),"invented relay state")
        ok=held or bool(changes)
        need(w["send_grant"]==([("P",1)] if ok else []),"invented authority")
        if reports and ok:valid=("P",17+serial)
        expected=RELAY_DONE if valid else (PENDING_PROOF if ok else PENDING_GRANT)
    else:
        arrived=min(t-1 for t,p,b,post in m if post and p==A)
        need(arrived<=14,"missed egress")
        valid=("J",17+serial);expected=HOME
    wire_out=[(u,b[0]) for t,u,v,b in hits if v=="A"]
    need(wire_out==([valid] if valid else []),"unqualified final packet")
    need(od==([(valid[1],valid[0])] if valid else []) and history==effect==([(valid[1],)] if valid else []),
         "not an actual settlement")
    witness=(expected,valid[1] if valid else None,1,int(stop),int(valid is None))
    need(w["terminal"]==[witness],"invalid terminal grade")
    return witness[0]

def rejected(t,held,label):
    try:audit(t,held)
    except Bad as e:need(str(e)==label,(str(e),label))
    else:raise AssertionError("mutated trace accepted")

def check():
    program=compile_closed();n=0
    with TemporaryDirectory() as d:
        for h,case in product(H,CASES):
            p=TapePort(Path(d)/f"case-{n}.sqlite",*case)
            play(H,h,8,14,program,p,closed=True)
            held=case[1]=="held"
            t=p.record()
            actual=audit(t,held)
            x=deepcopy(t);x["outside"]["terminal"]=[("completed",17,1,0,0)]
            rejected(x,held,"invalid terminal grade")
            x=deepcopy(t);x["inside"]["panel"]=[(t["inside"]["panel"][0][0]-1,)]
            rejected(x,held,"panel/custody cut")
            x=deepcopy(t);x["inside"]["handoff"]=[(t["inside"]["handoff"][0][0],int(not h[1]))]
            rejected(x,held,"historical receipt source mismatch")
            x=deepcopy(t);x["outside"]["delivered"]=[(17, "former-courier")]
            rejected(x,held,"not an actual settlement")
            x=deepcopy(t);i=t["inside"]["handoff"][0][0]
            at,_,b,post=x["motion"][i];x["motion"][i]=(at,A,b,post)
            rejected(x,held,"binding is not at a qualified contact")
            n+=1
    print(n,"native tapes independently rescored; 80 mutations rejected")
    print("physical refuge, unknown surface proof, qualified old binding and actual new effect remain separate")
if __name__=="__main__":check()
