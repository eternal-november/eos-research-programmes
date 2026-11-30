"""A single native physical path and radio history per executed scenario."""
from pathlib import Path
import json,subprocess,tempfile,sqlite3,sys
from source_grid import HOME,TARGET,RELAY,BHOME,CYCLE,BPERIOD,Actions,fresh,relay_display,seen_relay,Door,late_change,Floor,OBJECT,COLOR
from model import make,MAP,W
from wire import Radio
from score import score, adversaries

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

def run(exe,world,images,cap=6,must_return=False,order="early"):
    ack_due,surface_due,rebind=world[4:]
    facts=[]
    e=fresh(world[0],False); e.grid.set(*RELAY,None)
    r=fresh(world[0],True);r.agent_pos=BHOME;r.agent_dir=0 if world[3] else 2
    # Effective peer authority lives on its own source, not in A's image.
    first_apron=(7,6) if world[3] else (5,6)
    n=Radio(exe,cap)
    with tempfile.TemporaryDirectory() as d:
        db=sqlite3.connect(Path(d)/"receipt.db")
        peer=sqlite3.connect(Path(d)/"peer.db")
        peer.executescript("CREATE TABLE retained(effect PRIMARY KEY,payload BLOB); CREATE TABLE onward(effect PRIMARY KEY,payload BLOB,receiver,epoch); CREATE TABLE attempted(effect PRIMARY KEY,cut,receiver,epoch); CREATE TABLE grant(epoch PRIMARY KEY,x,y,phase,receiver,enabled); CREATE TABLE fences(epoch PRIMARY KEY,cut); INSERT INTO grant VALUES(1,6,6,0,'Far',1); CREATE TABLE gauges(x PRIMARY KEY,tick,measure); CREATE TABLE duties(kind PRIMARY KEY,status); INSERT INTO duties VALUES('egress','owed'),('gauges','owed'),('delivery','owed');")
        db.executescript("""
            CREATE TABLE duty(kind PRIMARY KEY,status);
            INSERT INTO duty VALUES('inspection','owed'),('delivery-confirmation','unconfirmed'),('egress','owed'),
                    ('side','owed');
            CREATE TABLE paid (cut PRIMARY KEY, data BLOB);
            CREATE TABLE charged_ack(cut PRIMARY KEY, data BLOB);
            CREATE TABLE paid_surface(cut PRIMARY KEY, data BLOB);
            CREATE TABLE exact (task PRIMARY KEY, sender, route, payload);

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
        def step_relay(k,offset=26):
            nonlocal clock
            r.step(Actions(CYCLE[clock]))
            clock=(clock+1)%BPERIOD
            x,y=pos(r)
            if x in (5,7) and y==6:
                measure=bytes(r.gen_obs()["image"]).hex()
                q=peer.execute("INSERT OR IGNORE INTO gauges VALUES(?,?,?)",(x,k+1,measure))
                if q.rowcount:
                    counters.append(k+1)
                    facts.append((32*(1+2*k)+offset,"sample",(x,y),measure))
                if peer.execute("SELECT count(*) FROM gauges").fetchone()==(2,):
                    peer.execute("UPDATE duties SET status='done' WHERE kind='gauges'")
                peer.commit()
        first=view()
        client=Client(images[first])
        trace=[];first_receipt=None;counters=[];local=[first]
        try:
            limit=images[first][2]
            for k in range(limit+1):
                a=client.ask("select",k)
                if a=="done":
                    assert done and carried
                    break
                t=1+2*k
                # Resolve the live physical apron with B's local authority.
                # The old grant is stored for audit, never used as permission.
                old=peer.execute("SELECT payload FROM retained WHERE effect=1").fetchone()
                if old is not None and not peer.execute("SELECT * FROM attempted").fetchone():
                    epoch,x,y,phase,receiver=peer.execute(
                        "SELECT epoch,x,y,phase,receiver FROM grant WHERE enabled=1").fetchone()
                    if clock==0 and epoch==2:
                        assert peer.execute("SELECT enabled FROM grant WHERE epoch=1").fetchone()==(0,)
                    if pos(r)==(x,y) and clock==phase:
                        measure=peer.execute("SELECT measure FROM gauges WHERE x=?",(x,)).fetchone()
                        if epoch==2:assert measure is not None and measure[0]
                        pledged=b"s"*surface_due
                        assert n.send(t,"J",receiver,pledged)==pledged
                        db.execute("INSERT INTO paid_surface VALUES(?,?)",(k,pledged))
                        if epoch==2:
                            # The new apron has a co-tenant, the gauge packet
                            # for this very arrival, paid ahead of the upload.
                            assert pos(r)==first_apron
                            assert n.send(t+.03125,"B",receiver,b"G")==b"G"
                        facts.append((32*t+2,"offer",epoch,receiver,pos(r),clock,old[0].hex()))
                        up=n.send(t+.0625,"C",receiver,old[0])
                        peer.execute("INSERT INTO attempted VALUES(1,?,?,?)",(k,receiver,epoch))
                        if up is not None:
                            assert up==b"IR"
                            peer.execute("INSERT INTO onward VALUES(1,?,?,?)",(up,receiver,epoch))
                            peer.execute("UPDATE duties SET status='done' WHERE kind='delivery'")
                        else:assert surface_due+(epoch==2)>4
                        peer.commit()
                before=pos(e);other=pos(r);stepped=False
                if a in MAP:
                    e.step(Actions(MAP[a]))
                    assert a!="F" or before!=pos(e), (world,k,before)
                    if not carried and pos(e)==TARGET:
                        carried=True
                        facts.append((32*t+3,"inspect",pos(e),b"IR".hex()))
                        if world[2]:
                            late_change(e);late_change(r)
                        assert db.execute("UPDATE duty SET status='done' WHERE kind='inspection' AND status='owed'").rowcount==1
                elif a=="relay":
                    assert carried and not sent and (returned or not must_return)
                    assert n.send(t+.125,"Q","Private",b"owed")==b"owed"
                    db.execute("INSERT INTO paid VALUES(?,?)",(k,b"owed"))
                    if order=="late" or (order=="alternate" and k%2):
                        step_relay(k,6);stepped=True
                    got=n.send(t+.25,"P","Private",b"IR",not seen_relay(e,pos(r)))
                    if got is not None:
                        assert got==b"IR"
                        peer.execute("INSERT OR IGNORE INTO retained VALUES(1,?)",(got,))
                        assert peer.execute("SELECT payload FROM retained WHERE effect=1").fetchone()==(b"IR",)
                        if first_receipt is None:
                            first_receipt=(k,pos(e),pos(r))
                            facts.append((32*t+9,"custody",got.hex()))
                            if rebind:
                                # Authored source event, effective only after
                                # this exact report has entered durable custody.
                                peer.commit()
                                peer.execute("UPDATE grant SET enabled=0 WHERE epoch=1")
                                peer.execute("INSERT INTO fences VALUES(1,?)",(k,))
                                peer.execute("INSERT INTO grant VALUES(2,?,?,1,'Surface2',1)",first_apron)
                                facts.append((32*t+10,"rebind",first_apron,"Surface2"))
                        peer.commit()
                elif a=="finish":
                    # Close only the locally observable physical duties.
                    # The surface receipt stays in B's ledger and is not read here.
                    assert pos(e)==HOME and carried and clock==0
                    db.execute("UPDATE duty SET status='done' WHERE kind='egress'")
                    done=True
                    for name,plant in (("A",e),("B",r)):
                        facts.append((32*t+26,"return",name,pos(plant)))
                    facts.append((32*t+27,"seal"))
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
                assert pos(e)!=pos(r) and not (before==pos(r) and other==pos(e))
                # B's own berth return settles independently, after its
                # two samples and the named upload attempt, not by A's ACK.
                if clock==0 and pos(r)==BHOME and counters==[1,5] and peer.execute("SELECT * FROM attempted").fetchone():
                    peer.execute("UPDATE duties SET status='done' WHERE kind='egress'")
                    peer.commit()
                trace.append(a);returned=returned or (carried and pos(e)==HOME)
                db.commit()
                local.append(view())
                client.send(("observe",k+1,local[-1]))
                result=client.recv()
                assert result[0]=="accepted"
            else:raise AssertionError("missing terminal branch")

            # External trace audit: not an input to the dispatcher.
            assert pos(r)==BHOME and pos(e)==HOME and clock==0
            assert dict(db.execute("SELECT * FROM duty"))=={
                "inspection":"done","delivery-confirmation":"unconfirmed","egress":"done",
                "side":"done"}
            assert counters==[1,5]
            assert first_receipt is not None
            assert peer.execute("SELECT * FROM retained").fetchall()==[(1,b"IR")]
            assert len(peer.execute("SELECT * FROM attempted").fetchall())==1
            surface=peer.execute("SELECT payload FROM onward").fetchall()
            assert surface==([(b"IR",)] if surface_due+rebind<=4 else [])
            assert dict(peer.execute("SELECT * FROM duties")) == {
                "egress":"done","gauges":"done","delivery":"done" if surface else "owed"}
            route="Surface2" if rebind else "Far"
            epoch=2 if rebind else 1
            assert peer.execute("SELECT receiver,epoch FROM attempted").fetchall()==[(route,epoch)]
            cut=peer.execute("SELECT cut FROM attempted").fetchone()[0]
            assert cut>first_receipt[0]
            assert cut%BPERIOD==(1 if rebind else 0)
            assert peer.execute("SELECT * FROM fences").fetchall()==([(1,first_receipt[0])] if rebind else [])
            assert peer.execute("SELECT receiver,epoch FROM onward").fetchall()==([(route,epoch)] if surface else [])
            uploads=[r for r in n.trace if r[1]=="C" and r[3]=="4952"]
            assert all(r[2]==route for r in uploads)
            assert sum(r[1:4]==("B","Surface2","47") for r in n.trace)==int(rebind)
            assert len(uploads)==1 and uploads[0][6]==2
            assert uploads[0][5]==("4952" if surface else "-")
            ack=db.execute("SELECT payload FROM exact").fetchall()
            assert bool(ack)==sent
            assert not sent or (ack==[(b"K",)] and ack_due==5)
            # Evaluator runs only after the native/service loop. Give it
            # neither the world cell nor this driver's own completion booleans.
            source=sorted(facts+n.events,key=lambda e:(e[0],{"offer":0,"radio":1}.get(e[1],2)))
            v=score(source)
            assert v.inspection and v.custody and v.egress and v.side and v.offered
            assert v.gauges==((5,6),(7,6)) and v.higher_notice==rebind
            assert (v.delivery=="on-time")==bool(surface)
            assert v.departure_bytes==sum(node[3] for node in n.debits.trace if node[1]=="tx")
            adversaries(source,v)
            # Optional immutable trace stream is written by the evaluator
            # after the outcome, never read back into the controller.
            if len(sys.argv)==3:
                with open(sys.argv[2],"a") as out:
                    print(json.dumps(source,separators=(",",":")),file=out)
            return len(trace),sent,bool(surface),tuple(local)
        finally:
            client.close();db.close();peer.close();n.close()

def order_control(exe):
    # Exact matched scope: preceding debit is already committed, and the
    # one gauge and two inspection bytes are tried in either order.
    # These small native counterfactuals are not independent missions.
    for paid in (3,4,5):
        outcomes=[]
        for arms in ((("B",b"G"),("C",b"IR")),(("C",b"IR"),("B",b"G"))):
            radio=Radio(exe,6)
            try:
                assert radio.send(1,"J","Surface2",b"s"*paid)==b"s"*paid
                outcomes.append(tuple(sorted(
                    payload for k,(owner,payload) in enumerate(arms)
                    if radio.send(1+(k+1)/16,owner,"Surface2",payload)==payload)))
            finally:radio.close()
        assert outcomes=={3:[(b"G",b"IR"),(b"G",b"IR")],
                          4:[(b"G",),(b"IR",)],5:[(b"G",),(b"G",)]}[paid]
    print("All six native order controls: at prior load four, reversal only exchanges the settled duty")

def main(exe):
    imgs,stats=make(hold_receipt=False)
    bound=stats[0][1]
    print(f"Common optical cell, exact robust partitioned horizon {bound}")
    groups={}; per={}
    for w in W:
        for order in ("early","late","alternate"):
            t,a,s,observations=run(exe,w,imgs,order=order)
            per[w,order]=observations
            assert t<=bound
            groups.setdefault(w[4:],[]).append((t,a,s))
    for (w,o),obs in per.items():
        assert all(obs==per[w[:5]+(b,w[6]),o] for b in (3,4,5))
    for w,rs in sorted(groups.items()):
        print(w,len(rs),min(x[0] for x in rs),max(x[0] for x in rs),sum(x[1] for x in rs),sum(x[2] for x in rs))
    order_control(exe)
    print("Source-only observer matches 288 ledgers; mutations do not gain false delivery or egress")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
