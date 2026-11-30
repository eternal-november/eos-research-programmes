"""A single native physical path and radio history per executed scenario."""
from pathlib import Path
import json,subprocess,tempfile,sqlite3,sys
from source_grid import HOME,TARGET,RELAY,BHOME,CYCLE,BPERIOD,Actions,fresh,relay_display,seen_relay,Door,late_change
from model import make,MAP,W
from wire import Radio

class Client:
    def __init__(self,installed):
        self.proc=subprocess.Popen([sys.executable,"-B",str(Path(__file__).with_name("serve_image.py"))],
                                   stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        self.send(installed[:2]);assert self.recv()==["ready"]
    def send(self,q):print(json.dumps(q),file=self.proc.stdin,flush=True)
    def recv(self):return json.loads(self.proc.stdout.readline())
    def ask(self,*q):
        self.send(q);res=self.recv();assert res[0]=="accepted",(q,res)
        return res[1]
    def close(self):
        self.proc.stdin.close()
        assert self.proc.wait(timeout=4)==0
        self.proc.stdout.close()

def run(exe,world,images,cap=6,negative=False,must_return=False,order="early"):
    e=fresh(world[0],False); e.grid.set(*RELAY,None)
    r=fresh(world[0],True);r.agent_pos=BHOME;r.agent_dir=0 if world[3] else 2
    n=Radio(exe,cap)
    with tempfile.TemporaryDirectory() as d:
        db=sqlite3.connect(Path(d)/"receipt.db")
        db.executescript("""
            CREATE TABLE duty(kind PRIMARY KEY,status);
            INSERT INTO duty VALUES('inspection','owed'),('delivery','owed'),('egress','owed'),
                    ('side','owed'),('gauges','owed'),('relay-egress','owed');
            CREATE TABLE paid (cut PRIMARY KEY, data BLOB);
            CREATE TABLE exact (task PRIMARY KEY, sender, route, payload);
            CREATE TABLE gauge (x PRIMARY KEY, tick, measure);
        """)
        assert n.send(.0625,"Side","Far",b"side")==b"side"
        db.execute("UPDATE duty SET status='done' WHERE kind='side'")
        e.step(Actions.forward);assert tuple(e.agent_pos)==(3,2)
        for y in range(1,4):
            obj=e.grid.get(4,y)
            if isinstance(obj,Door):obj.is_open=False;obj.is_locked=True
        carried=sent=done=returned=False
        clock=0
        def pos(v):return tuple(map(int,v.agent_pos))
        def view():
            # No side map, route ID or pose is explicitly read by the image.
            # The peer position is injected into the simulated camera only.
            return relay_display(e,pos(r)),carried,sent,done,returned,clock
        def step_relay(k):
            nonlocal clock
            r.step(Actions(CYCLE[clock]))
            clock=(clock+1)%BPERIOD
            x,y=pos(r)
            if x in (5,7) and y==6:
                measure=bytes(r.gen_obs()["image"]).hex()
                q=db.execute("INSERT OR IGNORE INTO gauge VALUES(?,?,?)",(x,k+1,measure))
                if q.rowcount:counters.append(k+1)
                if db.execute("SELECT count(*) FROM gauge").fetchone()==(2,):
                    db.execute("UPDATE duty SET status='done' WHERE kind='gauges'")
        first=view()
        client=Client(images[first])
        trace=[];first_receipt=None;counters=[]
        try:
            limit=images[first][2]
            for k in range(limit+1):
                a=client.ask("select",k)
                if a=="done":
                    assert done and carried and sent
                    break
                t=1+2*k
                old=pos(e);other=pos(r);stepped=False
                if a in MAP:
                    e.step(Actions(MAP[a]))
                    assert a!="F" or old!=pos(e), (world,k,old)
                    if not carried and pos(e)==TARGET:
                        carried=True
                        if world[2]:late_change(e)
                        assert db.execute("UPDATE duty SET status='done' WHERE kind='inspection' AND status='owed'").rowcount==1
                elif a=="relay":
                    assert carried and not sent and (returned or not must_return)
                    assert n.send(t,"Q","Private",b"owed")==b"owed"
                    db.execute("INSERT INTO paid VALUES(?,?)",(k,b"owed"))
                    if order=="late" or (order=="alternate" and k%2):
                        step_relay(k);stepped=True
                    got=n.send(t+.25,"P","Private",b"IR",not seen_relay(e,pos(r)))
                    if got is not None:
                        assert got==b"IR"
                        db.execute("INSERT INTO exact VALUES(1,?,?,?)",("P","Private",got))
                        db.execute("UPDATE duty SET status='done' WHERE kind='delivery'")
                        sent=True;first_receipt=(k,pos(e),pos(r))
                elif a=="finish":
                    assert pos(e)==HOME and pos(r)==BHOME and carried and sent and clock==0
                    db.execute("UPDATE duty SET status='done' WHERE kind IN ('egress','relay-egress')")
                    done=True
                else:assert a=="wait"
                if not done and not stepped:
                    step_relay(k)
                assert pos(e)!=pos(r) and not (old==pos(r) and other==pos(e))
                trace.append(a);returned=returned or (carried and pos(e)==HOME)
                db.commit()
                client.send(("observe",k+1,view()))
                result=client.recv()
                if result[0]=="refused":
                    assert negative and not sent
                    assert not db.execute("SELECT * FROM exact").fetchall()
                    assert db.execute("SELECT status FROM duty WHERE kind='delivery'").fetchone()==("owed",)
                    return ("refused",k,a)
                assert result[0]=="accepted"
            else:raise AssertionError("missing terminal branch")
            assert {r[1] for r in db.execute("SELECT kind,status FROM duty")}=={"done"}
            assert db.execute("SELECT payload FROM exact").fetchall()==[(b"IR",)]
            assert first_receipt is not None and counters==[1,5]
            return len(trace),first_receipt,tuple(counters)
        finally:
            client.close();db.close();n.close()

def main(exe):
    imgs,stats=make()
    assert len(imgs)==1 and len(W)==8
    print(f"Eight declared moving-relay histories; common optical cell, exact robust horizon {stats[0][1]}")
    for w in W:
        t,first,gauges=run(exe,w,imgs)
        print(w,t,first,gauges)
    seq,by=make(must_return=True)
    assert len(seq)==1 and stats[0][1]<by[0][1]
    j,_,_=run(exe,(2,True,False,True),imgs)
    u,_,_=run(exe,(2,True,False,True),seq,must_return=True)
    assert j<u
    print(f"Independent Bellman/fixed-point agreement; same-information mandatory-first-return optimum {by[0][1]}, matched native {j} versus {u}")
    bad=run(exe,(2,True,True,True),imgs,cap=5,negative=True)
    assert bad[0]=="refused" and bad[2]=="relay"
    print("At cap 5 a sighted physically moving receiver still cannot get the two-byte inspection report, and no false receipt is written")
    open_order,lo=make(hold_receipt=False)
    assert lo[0][1]>=stats[0][1]
    for w in W:
        for timing in ("early","late","alternate"):
            z=run(exe,w,open_order,order=timing)
            assert z[0]<=lo[0][1] and z[2]==(1,5)
    print(f"Native hold-free before/after-send envelope: robust horizon {lo[0][1]}, 24 joined mixed ordering paths")
    old_late=[]
    for w in W:
        z=run(exe,w,imgs,order="late",negative=True)
        if z[0]=="refused":old_late.append(w)
    assert old_late
    print(f"Expired single-cut contact invalidates the old scoped image on {len(old_late)} late branches; no false receipt")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
