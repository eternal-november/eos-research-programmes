"""A change witnessed by a writer is different from a fresh external diff."""
from collections import defaultdict
from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
import subprocess,sqlite3
from dataclasses import dataclass

HERE=Path(__file__).resolve().parent
INDEP="Independent:7"
@dataclass(frozen=True)
class Batch:
    seq:int
    gen:int
    row_scans:int
    client_scans:int
    wiped:int
    queue_wiped:int
    events:tuple
    receipts:tuple

class Bench:
    def __init__(self,n,cap=4):
        self.p=subprocess.Popen([str(HERE/"native"),str(cap),str(n)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
        self.snapshot_rows=0
    def call(self,text):
        print(text,file=self.p.stdin,flush=True)
        return self.line()
    def line(self):
        r=self.p.stdout.readline().split()
        assert r,("broker exit",self.p.poll())
        return r
    def snap(self):
        s,n,k,seq,gen=self.call("snapshot")
        assert s=="snap"
        self.fence=(int(seq),int(gen))
        rows={}
        for _ in range(int(n)):
            who,c,*dest=self.line()
            assert int(c)==len(dest)
            rows[who]=tuple(dest)
        active={x:int(g) for x,g in (self.line() for _ in range(int(k)))}
        self.snapshot_rows+=len(rows)+len(active)
        return rows,active
    def ledger(self,id):
        tag,x,y,g=self.call("ledger "+id)
        assert tag=="ledger"
        return int(x),int(y),int(g)
    def op(self,text):
        tag,*num=self.call(text);assert tag=="cut"
        seq,g,rs,cs,w,drop,n,m=map(int,num)
        return Batch(seq,g,rs,cs,w,drop,tuple(tuple(self.line()) for _ in range(n)),
                     tuple(tuple(self.line()) for _ in range(m)))
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=3)==0;self.p.stdout.close()

class Projection:
    def __init__(self,rows,active,seed=(0,0)):
        self.rows=dict(rows);self.active=dict(active)
        self.reversed=defaultdict(set)
        self.seq,self.gen=seed;self.healthy=True;self.affected=set()
        self.affected=set()
        self.read=0;self.edits=0
        for k,rs in self.rows.items():
            for r in rs:self.reversed[r].add(k)
    def target(self,k):
        if not self.healthy:raise ValueError("source qualification lost")
        self.read+=1
        return tuple((x,self.active[x]) for x in self.rows.get(k,()) if x in self.active)
    def admit(self,batch):
        if not self.healthy or not(batch.seq==self.seq+1 and batch.gen==self.gen+bool(batch.events)):
            self.healthy=False
            raise ValueError("missing originating writer transition")
        if any(t=="reset" for t,e,i in batch.events):
            assert batch.events==(("reset","-","-"),)
            old={k:self.target(k) for k in self.rows}
            changed={k for k,v in old.items() if v}
            self.affected={x for k in changed for x,_ in old[k]}
            assert batch.wiped==len(self.rows)
            self.edits+=len(self.rows)+sum(map(len,self.rows.values()))
            self.rows.clear();self.reversed.clear()
        else:
            possible={e for t,e,i in batch.events if t in ("add","remove")}
            for t,e,i in batch.events:
                if t in ("birth","retire"):
                    possible.update(self.reversed[i])
            before={k:self.target(k) for k in possible}
            for t,e,i in batch.events:
                self.edits+=1
                if t=="add":
                    assert i not in self.rows.get(e,())
                    self.rows[e]=self.rows.get(e,())+(i,)
                    self.reversed[i].add(e)
                elif t=="remove":
                    assert i in self.rows[e] and e in self.reversed[i]
                    self.rows[e]=tuple(x for x in self.rows[e] if x!=i)
                    self.reversed[i].remove(e)
                elif t=="birth":
                    assert i not in self.active
                    self.active[i]=batch.seq
                elif t=="retire":
                    del self.active[i]
                else:raise AssertionError(t)
            after={k:self.target(k) for k in possible}
            changed={k for k in possible if after[k]!=before[k]}
            self.affected={x for k in changed for d in (before,after) for x,_ in d[k]} | {
                i for t,_,i in batch.events if t in ("birth","retire")}
        self.seq,self.gen=batch.seq,batch.gen
        return changed

def flat_delta(old,new):
    def keys(s):
        a,active=s
        return {k:tuple((x,active[x]) for x in r if x in active) for k,r in a.items()}
    x,y=keys(old),keys(new)
    return {k for k in x.keys()|y.keys() if x.get(k,())!=y.get(k,())}

def account_keys(old,new,changed):
    # Compute which physical account proof keys can change based on
    # sibling recipients before and after; ordered endpoint certificate
    # still retains all live addresses, including unicast labels.
    return {x for a,b in (old,new) for k in changed for x in a.get(k,()) if x in b}

class Trial:
    def __init__(self,n,cap=4):
        self.native=Bench(n,cap)
        self.last=self.native.snap()
        self.obs=Projection(*self.last)
    def run(self,text):
        b=self.native.op(text)
        observer=self.obs.admit(b)
        current=self.native.snap()
        assert (self.obs.rows,self.obs.active)==current
        assert observer==flat_delta(self.last,current)
        affected=account_keys(self.last,current,observer) | {i for i in self.last[1].keys()|current[1].keys()
            if self.last[1].get(i)!=current[1].get(i)}
        assert self.obs.affected==affected and self.native.fence==(b.seq,b.gen)
        self.last=current
        return b,observer,affected
    def close(self):self.native.close()

def cost(n):
    e="Duty0:7";e2="Duty1:7"
    t=Trial(n)
    try:
        p=t.obs.read
        b,delta,accounts=t.run("bind Bank1 Duty0")
        assert delta=={e} and accounts=={"Bank0","Bank1"}
        assert (b.row_scans,b.client_scans,t.obs.read-p,len(b.events))==(0,1,2,1)
        p=t.obs.read
        du,delta,_=t.run("bind Bank1 Duty0")
        assert not du.events and not delta and t.obs.read==p and du.gen==b.gen
        p=t.obs.read
        off,delta,ac=t.run("off Bank1")
        assert delta=={e,e2} and ac=={"Bank0","Bank1"}
        assert (off.row_scans,off.client_scans,t.obs.read-p,len(off.events))==(n+2,n+3,4,3)
        # Binding may name an absent address; a later Register creates
        # an effective dependency without editing the endpoint row.
        assert t.run("bind Bank1 Duty1")[1]==set()
        inc,delta,_=t.run("on Bank1")
        assert delta=={e2} and len(inc.events)==1
        assert t.native.ledger("Bank1")== (0,0,inc.seq)
        assert t.run("on Bank1")[1]==set()
        orphan=t.run("on Outlier")
        assert not orphan[1] and orphan[2]=={"Outlier"}
        assert t.run("off Outlier")[2]=={"Outlier"}
        print(n,"endpoints; bind native slots",b.client_scans,"proof row reads 2;",
              "retire native rows",off.row_scans,"proof row reads 4;",
              "snapshot comparison rows",t.native.snapshot_rows)
    finally:t.close()

class CachedAccount:
    def __init__(self,projector):
        self.projection=projector
        self.stored={}
        self.built=0
    def invalidate(self,banks):
        for b in banks:self.stored.pop(b,None)
    def value(self,b):
        if not self.projection.healthy:raise ValueError("no qualified source head")
        if b not in self.stored:
            # Account's current closure of incoming admitted endpoints,
            # in addition to its actual active allocation identity.
            p=self.projection
            assert b in p.active
            self.stored[b]=(p.active[b],tuple(sorted(
                (e,p.target(e)) for e in p.reversed[b])))
            self.built+=1
        return self.stored[b]

def service(shared,guard):
    t=Trial(8)
    cache=CachedAccount(t.obs)
    def run(cmd):
        b,ds,a=t.run(cmd);cache.invalidate(a);return b,ds,a
    try:
        one=cache.value("Bank0");side=cache.value("Far")
        run("off Bank1")
        assert cache.value("Bank0") is one
        run("queue J Independent D")
        assert run("flush 0.0625")[0].receipts==(("Far","Independent","D"),)
        run("on Bank1")
        b,delta,a=run("bind "+("Bank0" if shared else "Bank1")+" Duty1")
        assert delta=={"Duty1:7"} and a==({"Bank0"} if shared else {"Bank1"})
        assert (cache.value("Bank0") is one)==(not shared)
        assert cache.value("Far") is side
        run("queue P Duty0 R")
        r=run("flush 0.125")[0].receipts
        assert r==(("Bank0","Duty0","R"),)
        ((dest,inc),)=t.obs.target("Duty1:7")
        account=cache.value(dest)
        assert account[0]==inc and ("Duty1:7",((dest,inc),)) in account[1]
        due=int(t.native.ledger(dest)[1])+4>4
        assert due==shared
        # Guard sees the effect-local account and current charge, checked
        # without copying any proof-side branch bit to dispatch.
        if guard and due:
            assert t.native.ledger("Q")[0]==0
            run("queue Q Duty1 NNNN")
            assert run("flush 1.375")[0].receipts==(("Bank0","Duty1","NNNN"),)
        else:
            run("queue Q Duty1 NNNN")
            d=run("flush 0.25")[0].receipts
            assert d==(() if shared else (("Bank1","Duty1","NNNN"),))
            assert t.native.ledger("Q")[:2]==(4,0)
            if shared:
                run("queue Q Duty1 NNNN")
                assert run("flush 1.375")[0].receipts==(("Bank0","Duty1","NNNN"),)
    finally:t.close()

def incarnation(with_restart):
    t=Trial(8)
    try:
        t.run("queue P Duty1 RRRR")
        assert t.run("flush 0.0625")[0].receipts==(("Bank1","Duty1","RRRR"),)
        before=t.native.ledger("Bank1")
        assert before==(0,4,0)
        routes=t.last[0].copy()
        if with_restart:
            t.run("off Bank1")
            b,_,_=t.run("on Bank1")
            t.run("bind Bank1 Duty1")
            assert t.last[0]==routes
            assert t.native.ledger("Bank1")== (0,0,b.seq)
        t.run("queue Q Duty1 N")
        arrival=t.run("flush 0.125")[0].receipts
        assert arrival==((("Bank1","Duty1","N"),) if with_restart else ())
    finally:t.close()

def reset():
    t=Trial(8)
    try:
        with TemporaryDirectory() as p,sqlite3.connect(Path(p)/"owed.db") as owner:
            owner.execute("CREATE TABLE owed(occ PRIMARY KEY,status)")
            owner.execute("INSERT INTO owed VALUES('old result','pending')");owner.commit()
            t.run("queue P Archive A")
            assert t.run("flush 0.0625")[0].receipts==(("J","Archive","A"),)
            assert t.native.ledger("J")[1]==1
            t.run("queue P Duty0 R")
            # Dispatcher had not yet run the queued effect.
            prior=t.native.ledger("P")
            b,d,bank=t.run("reset")
            assert b.wiped==10 and b.queue_wiped==1 and len(d)==10 and len(bank)==10
            assert not t.run("flush 0.125")[0].receipts
            assert t.native.ledger("P")==prior==(1,0,0)
            assert t.native.ledger("J")[1]==1
            assert owner.execute("SELECT status FROM owed").fetchone()==("pending",)
            t.run("bind Far Independent")
            t.run("queue J Independent D")
            assert t.run("flush 0.1875")[0].receipts==(("Far","Independent","D"),)
            t.run("bind Bank0 Duty0")
            t.run("queue P Duty0 R")
            assert t.run("flush 0.25")[0].receipts==(("Bank0","Duty0","R"),)
            owner.execute("UPDATE owed SET status='done' WHERE occ='old result'")
            assert owner.execute("SELECT status FROM owed").fetchone()==("done",)
    finally:t.close()

def missing():
    b=Bench(8)
    try:
        p=Projection(*b.snap())
        hidden=b.op("reset")
        still=b.op("queue P Duty0 R")
        try:p.admit(still)
        except ValueError:pass
        else:raise AssertionError("silence kept stale route")
        try:p.target("Duty0:7")
        except ValueError:pass
        else:raise AssertionError("stale routing certificate escaped")
        assert not b.op("flush 0.25").receipts
        assert len(hidden.events)==1
        state=b.snap()
        assert state[0]=={}
        fresh=Projection(*state,seed=b.fence)
        assert not fresh.target("Duty0:7")
        resumed=b.op("bind Bank0 Duty0")
        assert fresh.admit(resumed)=={"Duty0:7"}
    finally:b.close()

def main():
    for x in (8,64,256):cost(x)
    for s,g in product((False,True),repeat=2):service(s,g)
    for q in (False,True):incarnation(q)
    reset();missing()
    print("actual private reload, new shared debit and expired-debit return verified; global reset preserves owed job not queued packet")
    print("source mute cannot qualify a stale route; complete lifecycle event replaces full observer snapshot, not native writer work")
if __name__=="__main__":main()
