"""Source-backed multihop partition, exact custody carried to an independent owner."""
from frozen_family import *
from physical_partition_probe import links

H=((2,False),(2,True))
class Islands:
    def __init__(self,db,kind,changed=False):
        self.tape=[];self.actor=db;self.kind=kind;self.copy=None;self.changed=changed
        with sqlite3.connect(db) as c:
            c.executescript("""
                create table qualified(byte integer, scope integer);
                create table authority(generation integer); insert into authority values(1);
                create table delivered(proof integer, sender text);
                create table old_history(proof integer);
                create table survey_close(proof integer);
                create trigger carry_ok before insert on old_history when not exists
                    (select 1 from qualified join delivered on byte=proof where delivered.proof=new.proof)
                    begin select raise(abort,'not a certified origin');end;
                create trigger current_writer before insert on survey_close when not exists
                    (select 1 from old_history join qualified on byte=proof join authority on scope=generation
                     where old_history.proof=new.proof)
                    begin select raise(abort,'not current authority');end;""")
            # Declared synthetic one-byte vocabulary, installed by both owners.
            # 17/18 name this exact report under B's two available station scopes.
            c.executemany("insert into qualified values(?,1)",((17,),(18,)))

    def cut(self,p,b,n,cust):
        es,parts=links(2,{"head":A,"support":(0,1),"carrier":p,"receiver":b,"diagnostic":(4,3)},cust)
        assert p!=(4,3)
        assert not any({"head","receiver"}<=s for s in parts)
        self.tape.append((n,p,b,cust,es,parts))
    def diagnostic(self,r,p,b):
        es,_=links(2,{"receiver":b,"diagnostic":(4,3)},False)
        assert ("diagnostic","receiver") in es
        assert r.send("3.25","B","Far",b"G")[2]==b"G"
        if self.changed:
            with sqlite3.connect(self.actor) as c:c.execute("update authority set generation=2")
    def ack(self,r,db,phase,b):
        n,p,station,_,es,_=self.tape[-1]
        assert n==phase and station==b and ("carrier","receiver") in es
        with sqlite3.connect(db) as c:
            epoch,=c.execute("select serial from handoff where ts=?",(phase,)).fetchone()
        packet=b"K" if self.kind=="payload" else bytes([17+epoch])
        got=r.send(str(phase+4.5),"B","J",packet)[2]
        assert got==packet
        # Carrier only keeps the received, not a lookup of the remote ledger.
        self.copy=got if self.kind=="proof" else (b"Q" if self.kind=="payload" else b"X")
    def terminal(self,r,p,b,phase):
        assert p==A and self.copy is not None
        n,_,_,_,es,parts=self.tape[-1]
        assert n==phase and ("carrier","head") in es
        assert phase+5.5<24
        m=r.send("24","J","A",self.copy)[2]
        self.head_view=r.tape[-1]
        assert m==self.copy
        with sqlite3.connect(self.actor) as c:
            c.execute("insert into delivered values(?,'J')",(m[0],))
            try:c.execute("insert into old_history values(?)",(m[0],))
            except sqlite3.IntegrityError:assert self.kind!="proof"
            else:
                assert self.kind=="proof"
                try:c.execute("insert into survey_close values(?)",(m[0],))
                except sqlite3.IntegrityError:assert self.changed
                else:assert not self.changed
    def verify(self):
        with sqlite3.connect(self.actor) as c:
            assert c.execute("select count(*) from old_history").fetchone()==(int(self.kind=="proof"),)
            assert c.execute("select count(*) from survey_close").fetchone()==(int(self.kind=="proof" and not self.changed),)
        # Even time-varying forwarding without the carrier cannot bridge:
        # deleting J, the union of all remaining edges stays separated.
        near={"head","support"}
        assert all((x in near)==(y in near)
                   for _,_,_,_,es,_ in self.tape for x,y in es if "carrier" not in (x,y))
        off=[t for t,p,b,ok,es,parts in self.tape if not any({"carrier","head"}<=s for s in parts)]
        assert off and max(off)-min(off)+1==len(off) and len(off)>=2
        return len(off)
if __name__=="__main__":
    img=compile_image(H,8,14,"partition:surface-consumes-receipt")
    with TemporaryDirectory() as work:
        outcomes={}
        for i,(actor,kind,change) in enumerate(product(H,("proof","payload","unknown"),(False,True))):
            s=Islands(Path(work)/f"s{i}.sqlite",kind,change)
            x=play(H,actor,8,14,img,s)
            assert x[0]<=8 and x[1]<=14 and s.verify() in (2,9)
            outcomes[actor,kind,change]=s.head_view
        for change in (False,True):
            assert outcomes[H[0],"payload",change]==outcomes[H[1],"payload",change]
            assert outcomes[H[0],"proof",change]!=outcomes[H[1],"proof",change]
    print("12 native traces: interior diagnostic and custody, followed by physical export of one qualified byte")
    print("surface and receiver stay in disjoint transitive radio components at every sampled cut")
    print("a locally revoked grant blocks the new action without rejecting the historical receipt")
