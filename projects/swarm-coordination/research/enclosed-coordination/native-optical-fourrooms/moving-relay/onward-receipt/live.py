"""A single native physical path and radio history per executed scenario."""
from pathlib import Path
import json,subprocess,tempfile,sqlite3,sys
from source_grid import HOME,TARGET,RELAY,BHOME,CYCLE,BPERIOD,Actions,fresh,relay_display,seen_relay,Door,late_change,Floor,OBJECT,COLOR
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

def run(exe,world,images,cap=6,negative=False,must_return=False,order="early",ack_due=5,surface_due=4):
    e=fresh(world[0],False); e.grid.set(*RELAY,None)
    r=fresh(world[0],True);r.agent_pos=BHOME;r.agent_dir=0 if world[3] else 2
    n=Radio(exe,cap)
    with tempfile.TemporaryDirectory() as d:
        db=sqlite3.connect(Path(d)/"receipt.db")
        peer=sqlite3.connect(Path(d)/"peer.db")
        peer.executescript("CREATE TABLE retained(effect PRIMARY KEY,payload BLOB); CREATE TABLE onward(effect PRIMARY KEY,payload BLOB);")
        db.executescript("""
            CREATE TABLE duty(kind PRIMARY KEY,status);
            INSERT INTO duty VALUES('inspection','owed'),('delivery','owed'),('egress','owed'),
                    ('side','owed'),('gauges','owed'),('relay-egress','owed');
            CREATE TABLE paid (cut PRIMARY KEY, data BLOB);
            CREATE TABLE charged_ack(cut PRIMARY KEY, data BLOB);
            CREATE TABLE paid_surface(cut PRIMARY KEY, data BLOB);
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
                # Enqueue the independently owed onward delivery from B's
                # own durable ledger at its actual apron, before A acts.
                old=peer.execute("SELECT payload FROM retained WHERE effect=1").fetchone()
                if old is not None and pos(r)==BHOME and clock==0 and not peer.execute("SELECT * FROM onward").fetchall():
                    pledged=b"s"*surface_due
                    assert n.send(t,"J","Far",pledged)==pledged
                    db.execute("INSERT INTO paid_surface VALUES(?,?)",(k,pledged))
                    up=n.send(t+.0625,"C","Far",old[0])
                    if up is not None:
                        assert up==b"IR"
                        peer.execute("INSERT INTO onward VALUES(1,?)",(up,))
                        peer.commit()
                    else:assert negative and surface_due==5
                old=pos(e);other=pos(r);stepped=False
                if a in MAP:
                    e.step(Actions(MAP[a]))
                    assert a!="F" or old!=pos(e), (world,k,old)
                    if not carried and pos(e)==TARGET:
                        carried=True
                        if world[2]:
                            late_change(e);late_change(r)
                        assert db.execute("UPDATE duty SET status='done' WHERE kind='inspection' AND status='owed'").rowcount==1
                elif a=="relay":
                    assert carried and not sent and (returned or not must_return)
                    assert n.send(t+.125,"Q","Private",b"owed")==b"owed"
                    db.execute("INSERT INTO paid VALUES(?,?)",(k,b"owed"))
                    if order=="late" or (order=="alternate" and k%2):
                        step_relay(k);stepped=True
                    got=n.send(t+.25,"P","Private",b"IR",not seen_relay(e,pos(r)))
                    if got is not None:
                        assert got==b"IR"
                        peer.execute("INSERT OR IGNORE INTO retained VALUES(1,?)",(got,))
                        assert peer.execute("SELECT payload FROM retained WHERE effect=1").fetchone()==(b"IR",)
                        peer.commit()
                        if first_receipt is None:first_receipt=(k,pos(e),pos(r))
                elif a=="finish":
                    assert pos(e)==HOME and pos(r)==BHOME and carried and sent and clock==0
                    onward=peer.execute("SELECT * FROM onward").fetchall()
                    if not onward:
                        # This is the evidence audit/commit boundary. A's
                        # old installed choice alone cannot settle surface work.
                        assert negative and surface_due==5
                        assert db.execute("SELECT status FROM duty WHERE kind='delivery'").fetchone()==("owed",)
                        return ("surface-owed",k,sent)
                    assert onward==[(1,b"IR")]
                    db.execute("UPDATE duty SET status='done' WHERE kind IN ('egress','relay-egress','delivery')")
                    done=True
                else:assert a=="wait"
                old=peer.execute("SELECT payload FROM retained WHERE effect=1").fetchone()
                if not done and old is not None:
                    # B decides from its own optical field and retained
                    # input. It does not read whether A got a prior ACK.
                    x,y=pos(e)
                    saved=r.grid.get(x,y);r.grid.set(x,y,Floor("red"))
                    vx,vy=r.get_view_coords(x,y)
                    seen=(min(vx,vy)>=0 and max(vx,vy)<r.agent_view_size and
                          tuple(map(int,r.gen_obs()["image"][vx,vy]))==(OBJECT["floor"],COLOR["red"],0))
                    r.grid.set(x,y,saved)
                    if seen:
                        pledged=b"a"*ack_due
                        assert n.send(t+.375,"Side","Base",pledged)==pledged
                        db.execute("INSERT INTO charged_ack VALUES(?,?)",(k,pledged))
                        ack=n.send(t+.5,"C","Base",b"K")
                        if ack is not None:
                            assert ack==b"K"
                            db.execute("INSERT OR IGNORE INTO exact VALUES(1,?,?,?)",("C","Base",ack))
                            sent=True
                if not done and not stepped:step_relay(k)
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
            assert db.execute("SELECT payload FROM exact").fetchall()==[(b"K",)]
            assert peer.execute("SELECT * FROM onward").fetchall()==[(1,b"IR")]
            assert first_receipt is not None and counters==[1,5]
            return len(trace),first_receipt,tuple(counters)
        finally:
            client.close();db.close();peer.close();n.close()

def main(exe):
    imgs,stats=make(hold_receipt=False)
    print(f"Common optical cell, exact robust onward horizon {stats[0][1]}")
    for w in W:
        for order in ("early","late"):
            t,r,g=run(exe,w,imgs,order=order)
            assert t<=stats[0][1] and g==(1,5)
            print(w,order,t,r)
    w=(2,True,True,True)
    a=run(exe,w,imgs,negative=True,ack_due=6)
    b=run(exe,w,imgs,negative=True,surface_due=5)
    assert a[0]=="refused" and b[0]=="surface-owed" and b[2]
    print("Reverse capacity loss cannot fake an acknowledgment; retained custody and valid ACK cannot settle a blocked onward delivery")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
