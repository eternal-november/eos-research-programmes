"""Exercise a second source change after custody, before surface settlement."""
from partition_custody import *
from world import xy
REFUGE=(2,0);RELAY=(1,0)
STOP=frozenset({edge(REFUGE,RELAY)})

class ReturnPort(Islands):
    def __init__(self,db,stop,grant,scope,reverse=False,long=False):
        super().__init__(db,"proof")
        self.stop,self.grant,self.scope=stop,grant,scope
        self.reverse,self.long=reverse,long
        self.cutoff=None
        with sqlite3.connect(db) as c:
            c.executescript("""
                create table retired(who text primary key);
                create table relay_received(proof integer);
                create table send_grant(who text primary key, authority integer);
                create table grant_notice(who text primary key, epoch integer);
                create table safe_stage(x integer,y integer,tick integer);
                create trigger live_grant before insert on delivered when exists(select 1 from retired)
                  and (new.sender!='P' or not exists(select 1 from relay_received join send_grant on proof=new.proof
                    where who='P' and authority=1))
                  begin select raise(abort,'no permission for active relay');end;""")
            if grant=="held":
                assert scope
                c.execute("insert into send_grant values('P',1)")
    def cut(self,p,b,n,cust):
        super().cut(p,b,n,cust)
        poses={"head":A,"support":(0,1),"carrier":p,"receiver":b,"diagnostic":(4,3)}
        if cust and p==REFUGE and self.stop:poses["relay"]=RELAY
        es,parts=links(2,poses,cust)
        if "relay" in poses:
            assert not any({"head","receiver"}<=s for s in parts)
        self.last=(n,p,b,cust,es)
    def halt(self,r,p,b,phase,cust,db,a):
        if not self.stop or not cust or p!=REFUGE:return False
        assert a=="M10"
        got=self.exchange(r,p,b,phase,cust,db)
        self.export(r,p,b,phase,got)
        return True
    def exchange(self,r,p,b,phase,cust,db):
        assert self.stop and p==REFUGE and cust
        self.cutoff=phase
        k=2
        assert RELAY not in bfs(k,REFUGE,b,STOP|graph_law(2,True))
        d=bfs(k,A,b,STOP|graph_law(2,True));assert REFUGE not in d and d[RELAY]==1
        assert not block(REFUGE,RELAY,MAZES[k].boxes+(panel(PANEL),),Q(0))
        assert self.copy is not None
        assert self.last[:4]==(phase,p,b,cust)
        es=self.last[-1];assert ("carrier","relay") in es and ("head","relay") in es
        # The original courier cannot execute its next edge. This is an
        # authorized safe-stop case, not a custody rollback.
        with sqlite3.connect(self.actor) as c:
            c.execute("insert into retired values('J')")
            c.execute("insert into safe_stage values(?,?,?)",(*p,phase))
        ends=phase+(5.6 if self.long else 4.9)
        def instruction(time):
            # C is the head's separately qualified authority endpoint.
            assert ("head","relay") in es
            note=r.send(str(time),"C","P",b"L",not self.scope or time>=ends)[2]
            if note==b"L":
                with sqlite3.connect(self.actor) as c:
                    c.execute("insert into grant_notice values('P',1)")
                    c.execute("insert into send_grant values('P',1)")
            return note
        def evidence(time):
            got=r.send(str(time),"J","P",self.copy,time>=ends)[2]
            if got is not None:
                with sqlite3.connect(self.actor) as c:c.execute("insert into relay_received values(?)",(got[0],))
            return got
        first=phase+4.1;second=phase+(5.4 if self.long else 4.4)
        if self.grant=="fresh" and self.reverse:
            got=evidence(first);instruction(second)
        elif self.grant=="fresh":
            instruction(first);got=evidence(second)
        else:got=evidence(first)
        if self.grant=="fresh" and self.scope and not self.long:
            # The later receiving epoch would have space, but the temporary
            # transfer aperture has closed. The source enacts that boundary.
            tail=evidence(phase+5.7) if not self.reverse else instruction(phase+5.7)
            assert tail is None
        # Final settlement has a separate short-range receiving service.
        # Direct RF elsewhere is not a qualified source action at this port.
        def short(a,b):
            return sum((x-y)**2 for x,y in zip(xy(a),xy(b)))<=9
        assert not short(p,A) and short(RELAY,A)
        assert r.send(str(phase+6.8),"J","A",self.copy,not short(p,A))[2] is None
        with sqlite3.connect(db) as c:assert c.execute("select count(*) from handoff").fetchone()==(1,)
        return got
    def export(self,r,p,b,phase,got):
        with sqlite3.connect(self.actor) as c:
            has=c.execute("select count(*) from send_grant where who='P'").fetchone()[0]
            if got and has:
                received=r.send("24","P","A",got)[2];assert received==got
                try:c.execute("insert into delivered values(?,'J')",(got[0],))
                except sqlite3.IntegrityError:pass
                else:raise AssertionError("retired delivery origin falsely accepted")
                c.execute("insert into delivered values(?,'P')",(got[0],))
                c.execute("insert into old_history values(?)",(got[0],))
                c.execute("insert into survey_close values(?)",(got[0],))
            else:
                # A received copy or current permission alone cannot settle.
                assert c.execute("select count(*) from delivered").fetchone()==(0,)
                assert c.execute("select count(*) from relay_received").fetchone()==(int(got is not None),)
    def finish(self):
        with sqlite3.connect(self.actor) as c:
            assert c.execute("select count(*) from safe_stage").fetchone()==(int(self.stop),)
            expected=not self.stop or self.grant=="held" or self.grant=="fresh" and self.scope and self.long
            assert c.execute("select count(*) from survey_close").fetchone()==(int(expected),)
            if self.stop and self.grant=="fresh" and self.scope:
                assert c.execute("select count(*) from grant_notice").fetchone()==(int(not self.reverse or self.long),)
                assert c.execute("select count(*) from relay_received").fetchone()==(int(self.reverse or self.long),)

def main():
    img=compile_image(H,8,14,"cave-contingent-return")
    controls=((False,"absent",False,False,False),(True,"held",True,False,False),
              (True,"fresh",True,False,False),(True,"fresh",True,True,False),
              (True,"fresh",True,False,True),(True,"fresh",True,True,True),
              (True,"fresh",False,False,False),(True,"absent",False,False,False))
    with TemporaryDirectory() as w:
        for i,(h,opts) in enumerate(product(H,controls)):
            adapter=ReturnPort(Path(w)/f"{i}.sqlite",*opts)
            z=play(H,h,8,14,img,adapter)
            assert z[0]<=8 and z[1]<=14
            adapter.finish()
    print("16 native traces: qualified source chooses a different deliverer after the return cut")
    print("one receive epoch cannot accept separately issued authority and the receipt")
    print("certified staging and interior diagnostic survive; no unearned new closure")
if __name__=="__main__":main()
