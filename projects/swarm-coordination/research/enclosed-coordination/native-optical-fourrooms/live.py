"""A single native physical path and radio history per executed scenario."""
from pathlib import Path
import json,subprocess,tempfile,sqlite3,sys
from source_grid import HOME,TARGET,Actions,fresh,observe,links,Door,late_change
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

def run(exe,world,images,cap=6,negative=False,must_return=False):
    e=fresh(world[0],False)
    n=Radio(exe,cap)
    with tempfile.TemporaryDirectory() as d:
        db=sqlite3.connect(Path(d)/"receipt.db")
        db.executescript("""
            CREATE TABLE duty(kind PRIMARY KEY,status);
            INSERT INTO duty VALUES('inspection','owed'),('delivery','owed'),('egress','owed'),('side','owed');
            CREATE TABLE paid (cut PRIMARY KEY, data BLOB);
            CREATE TABLE exact (task PRIMARY KEY, sender, route, payload);
        """)
        # Actual earlier productive duty and mobility precede the gate event.
        assert n.send(.0625,"Side","Far",b"side")==b"side"
        db.execute("UPDATE duty SET status='done' WHERE kind='side'")
        e.step(Actions.forward)
        assert tuple(e.agent_pos)==(3,2)
        if world[1]:
            for y in range(1,4):
                obj=e.grid.get(4,y)
                if isinstance(obj,Door):
                    obj.is_open=False;obj.is_locked=True
        carried=sent=done=returned=False
        first=(observe(e),carried,sent,done,returned)
        client=Client(images[first])
        trace=[]; first_receipt=None
        try:
            limit=images[first][2]
            for k in range(limit+1):
                a=client.ask("select",k)
                if a=="done":
                    assert done and carried and sent
                    break
                t=1+2*k
                if a in MAP:
                    old=tuple(e.agent_pos)
                    e.step(Actions(MAP[a]))
                    assert a!="F" or old!=tuple(e.agent_pos), (world,k,old)
                    if not carried and tuple(e.agent_pos)==TARGET:
                        carried=True
                        if world[2]:late_change(e)
                        assert db.execute("UPDATE duty SET status='done' WHERE kind='inspection' AND status='owed'").rowcount==1
                elif a in ("base","relay"):
                    assert carried and not sent and (returned or not must_return)
                    endpoint="Base" if a=="base" else "Private"
                    assert n.send(t,"Q",endpoint,b"owed")==b"owed"
                    db.execute("INSERT INTO paid VALUES(?,?)",(k,b"owed"))
                    got=n.send(t+.25,"P",endpoint,b"IR",
                        not (links(e,world[1]) and a==("relay" if world[1] else "base")))
                    if got is not None:
                        assert got==b"IR"
                        db.execute("INSERT INTO exact VALUES(1,?,?,?)",("P",endpoint,got))
                        db.execute("UPDATE duty SET status='done' WHERE kind='delivery'")
                        sent=True;first_receipt=(k,endpoint,tuple(map(int,e.agent_pos)))
                elif a=="finish":
                    assert tuple(e.agent_pos)==HOME and carried and sent
                    db.execute("UPDATE duty SET status='done' WHERE kind='egress'")
                    done=True
                else:raise AssertionError(a)
                trace.append(a)
                db.commit()
                returned=returned or (carried and tuple(e.agent_pos)==HOME)
                actual=(observe(e),carried,sent,done,returned)
                client.send(("observe",k+1,actual))
                result=client.recv()
                if result[0]=="refused":
                    assert negative and not sent
                    assert not db.execute("SELECT * FROM exact").fetchall()
                    assert db.execute("SELECT status FROM duty WHERE kind='side'").fetchone()==("done",)
                    assert db.execute("SELECT status FROM duty WHERE kind='delivery'").fetchone()==("owed",)
                    return ("refused",k,a,result[1])
                assert result[0]=="accepted"
                if negative and cap<6 and a in ("base","relay"):
                    assert not sent and not db.execute("SELECT * FROM exact").fetchall()
                    raise AssertionError("unexpected installed provenance branch on charged loss")
            else:raise AssertionError("missing terminal branch")
            assert {r[1] for r in db.execute("SELECT kind,status FROM duty")}=={"done"}
            assert db.execute("SELECT payload FROM exact").fetchall()==[(b"IR",)]
            assert first_receipt is not None
            return len(trace),first_receipt,tuple(trace)
        finally:
            client.close();db.close();n.close()

def main(exe):
    imgs,stats=make()
    print(f"{len(W)} public development histories and {len(imgs)} initial local optical cells")
    print("Exact Bellman and independent fixed-point control agree on every initial cell deadline")
    for w in W:
        t,first,trace=run(exe,w,imgs)
        print(w,int(t),first, "".join({"L":"L","R":"R","F":"F","base":"B","relay":"P","finish":"X"}[x] for x in trace))
    print("Opening the old gate and locking the far gate after capture changes the continuation while the exact relay report is owed.")
    print("The independent side callback and inspection, named relay receipt, and local egress all finish.")
    from source_grid import contact_at
    assert all(not contact_at(w,*HOME,a) for w in W if w[1] for a in range(4))
    before,_=make(tuple(w for w in W if not w[2]))
    for w in W:
        if w[2]:
            r=run(exe,w,before,negative=True)
            assert r[0]=="refused"
    for w in ((1,False,False),(2,True,True)):
        r=run(exe,w,imgs,cap=5,negative=True)
        assert r[0]=="refused" and r[2] in ("base","relay")
    print("Three out-of-scope post-capture edits and two over-cap deliveries are refused without false settlement")
    seq,by=make(must_return=True)
    assert [x[0] for x in by]==[x[0] for x in stats]
    print("Joint and first-return-only upload earliest robust bounds:")
    for (scope,joint),(_,split) in zip(stats,by):
        assert split>=joint
        print(scope,joint,split)
    w=(1,True,False)
    t,_,_=run(exe,w,seq,must_return=True)
    j,_,_=run(exe,w,imgs)
    assert t>j
    print("Matched native first-return restriction completes later:",j,t)
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
