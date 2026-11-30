"""Finite truthful source model. Source revisions become effective at the writer's registry.

Source-private values are not available to either selector or to the writer.
Wired scoped round metadata is a fixture dependency, not free radio payload in a field claim.
"""
from dataclasses import dataclass
import sqlite3
import subprocess
import tempfile
from pathlib import Path
from itertools import product
import sys

N=31
OWNERS=("P","J")

class Owner:
    def __init__(self,file,role,bound):
        self.db=sqlite3.connect(file)
        self.role=role
        self.db.executescript("""
        CREATE TABLE private(epoch INTEGER PRIMARY KEY,bound INTEGER NOT NULL);
        CREATE TABLE answered(epoch, round, quote, vote, PRIMARY KEY(epoch,round));
        """)
        self.replace(0,bound)

    def replace(self,epoch,bound):
        with self.db:
            self.db.execute("INSERT INTO private VALUES(?,?)",(epoch,bound))

    def answer(self,epoch,r,wire_quote):
        if wire_quote=="-":return None
        p=ord(wire_quote)-64
        e,b=self.db.execute("SELECT * FROM private ORDER BY epoch DESC LIMIT 1").fetchone()
        if e!=epoch:return None
        yes=int(b<=p if self.role=="P" else p<=b)
        with self.db:
            self.db.execute("INSERT INTO answered VALUES(?,?,?,?)",(epoch,r,p,yes))
        return str(yes)

@dataclass(frozen=True)
class Vote:
    owner:str
    epoch:int
    round:int
    quote:int
    yes:bool

class Writer:
    def __init__(self,path):
        self.db=sqlite3.connect(path)
        self.db.executescript("""
        CREATE TABLE scope(owner PRIMARY KEY, epoch NOT NULL);
        INSERT INTO scope VALUES('P',0),('J',0);
        CREATE TABLE mailbox(owner,epoch,round,quote,vote,PRIMARY KEY(owner,round));
        CREATE TABLE owed(id PRIMARY KEY,status NOT NULL);
        INSERT INTO owed VALUES('old','owed'),('side','owed'),('heat','owed'),('follow','owed');
        CREATE TABLE position(id PRIMARY KEY,x, next_owner);
        INSERT INTO position VALUES(1,0,'J');
        CREATE TABLE effect(id PRIMARY KEY,r,q);
        """)
    def scope(self):
        return dict(self.db.execute("SELECT owner,epoch FROM scope"))
    def replace(self,owner,e):
        with self.db:
            assert e>self.scope()[owner]
            self.db.execute("UPDATE scope SET epoch=? WHERE owner=?",(e,owner))
    def receive(self,obs):
        with self.db:
            self.db.execute("INSERT INTO mailbox VALUES(?,?,?,?,?)",
                            (obs.owner,obs.epoch,obs.round,obs.quote,obs.yes))
    def service(self,job):
        assert job in ("old","side")
        with self.db:
            assert self.db.execute("UPDATE owed SET status='done' WHERE id=? AND status='owed'",(job,)).rowcount==1
    def commit(self,r,q,clear):
        self.db.execute("BEGIN IMMEDIATE")
        epochs=self.scope()
        votes=list(self.db.execute("SELECT owner,epoch,quote,vote FROM mailbox WHERE round=?",(r,)))
        # Exact two delivered approvals for this quote/round plus current scope at writer.
        accept=clear and set(votes)=={(x,epochs[x],q,1) for x in OWNERS}
        if accept:
            assert self.db.execute("UPDATE position SET x=1,next_owner='P' WHERE x=0").rowcount==1
            self.db.execute("INSERT INTO effect VALUES('heat',?,?)",(r,q))
            self.db.execute("UPDATE owed SET status='done' WHERE id='heat'")
        self.db.commit()
        return bool(accept)
    def follow(self,actor):
        with self.db:
            if self.db.execute("UPDATE position SET x=2 WHERE x=1 AND next_owner=?",(actor,)).rowcount:
                self.db.execute("UPDATE owed SET status='done' WHERE id='follow'")

def values(mode,history,scope):
    if mode=="stale":current=history
    elif mode=="reset":
        # Entire assembled context is discarded at a scope change.
        current=[v for v in history if not v.round<3 or scope=={"P":0,"J":0}]
    else:current=[v for v in history if v.epoch==scope[v.owner]]
    if mode=="direct":
        return [p for p in range(1,N+1) if all(v.yes or
            (p>v.quote if v.owner=="P" else p<v.quote) for v in current)]
    lo=max((v.quote+1 for v in current if v.owner=="P" and not v.yes),default=1)
    hi=min((v.quote-1 for v in current if v.owner=="J" and not v.yes),default=N)
    return list(range(lo,hi+1))

class Radio:
    def __init__(self,exe,cap):
        self.proc=subprocess.Popen([exe,str(cap)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        self.trace=[]
    def send(self,t,src,dst,payload,lost=False):
        print(t,src,dst,payload,int(lost),file=self.proc.stdin,flush=True)
        q,tx,rx=self.proc.stdout.readline().split()
        self.trace.append((t,src,dst,payload,lost,q,int(tx),int(rx)))
        assert q in ("-",payload)
        return q
    def close(self):
        self.proc.stdin.close()
        assert self.proc.wait(timeout=4)==0
        self.proc.stdout.close()

def run(exe,mode,lower,old_upper,new_upper,cap,shared,mutation):
    with tempfile.TemporaryDirectory() as w:
        a=Owner(Path(w)/"left.db","P",lower)
        b=Owner(Path(w)/"right.db","J",old_upper)
        x=Writer(Path(w)/"writer.db")
        n=Radio(exe,cap)
        def revise(u):
            e=x.scope()["J"]+1
            b.replace(e,u)
            x.replace("J",e)  # announced, locally effective after this event
        try:
            assert n.send(.0625,"Q","Base","owed")=="owed";x.service("old")
            assert n.send(.125,"Side","Far","side")=="side";x.service("side")
            history=[]; quotes=[]; applied=None; refusal=False
            for r in range(1,6):
                if r==3:revise(new_upper)
                scope=x.scope()
                v=values(mode,history,scope)
                if not v:continue
                p=v[(len(v)-1)//2]
                # Retry uninformative silence only within this bounded source schedule.
                t=.25+1.5*(r-1)
                quotes.append((r,p))
                responses=[]
                deliveries=[n.send(t+i/16,"Base",src,chr(64+p))
                            for i,src in enumerate(OWNERS)]
                for i,(src,owner,qq) in enumerate(zip(OWNERS,(a,b),deliveries)):
                    ans=owner.answer(scope[src],r,qq)
                    if ans is None:continue
                    q=n.send(t+.25+i/16,src,"Base" if shared else "Private",ans,
                             lost=(mutation=="lost" and r==5 and src=="J"))
                    if q!="-":
                        vote=Vote(src,scope[src],r,p,q=="1")
                        x.receive(vote);responses.append(vote)
                history.extend(responses)
                if len(responses)==2 and all(v.yes for v in responses):
                    if mutation=="after":revise(1)
                    if x.commit(r,p,clear=mutation!="blocked"):
                        applied=(r,p)
                        x.follow("J");x.follow("P")
                    else:refusal=True
                    break
            ds=dict(x.db.execute("SELECT id,status FROM owed"))
            assert ds=={"old":"done","side":"done",
                        "heat":"done" if applied else "owed","follow":"done" if applied else "owed"}
            assert x.db.execute("SELECT x FROM position").fetchone()==(2 if applied else 0,)
            return applied,quotes,refusal,tuple(n.trace)
        finally:
            n.close()
            for s in (a,b,x):s.db.close()

def main(exe):
    cases=0
    for target,pre in product(range(25,32),(20,31)):
        a=run(exe,"scoped",target,pre,target,6,True,"ok")
        b=run(exe,"direct",target,pre,target,6,True,"ok")
        assert a==b and a[0] is not None and a[0][1]==target
        whole=run(exe,"reset",target,pre,target,6,True,"ok")
        assert bool(whole[0])==(target==28)
        bad=run(exe,"stale",target,pre,target,6,True,"ok")
        # The right bound once cut away the entire surviving half.
        assert bool(bad[0])==(pre==31)
        cases+=4
    for cap,shared,mut in product((4,5,6),(False,True),("ok","lost","after","blocked")):
        a=run(exe,"scoped",25,31,25,cap,shared,mut)
        b=run(exe,"direct",25,31,25,cap,shared,mut)
        assert a==b
        assert bool(a[0])==(mut=="ok" and (not shared or cap>=5))
        # Actual post-response ownership change and clearance veto precede effect.
        if mut in ("after","blocked") and (not shared or cap>=5):assert a[2]
        cases+=2
    print(f"{cases} joined native-radio/source-writer paths; independent old and side callbacks all retained")
    print("seven singleton settlements remain possible: selective transport covers all in three rounds; a fresh 31-price search cannot guarantee that cutoff")
    print("discard retired refusal only; exact new paired approvals and the writer's current scopes still required")
    print("same-information monotone constraint rebuild ties; expired authority, lost last vote and veto leave both new duties owed")

if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
