"""A bounded pruning certificate, consumed after two actual writer-clock amendments.

Native accounting and the source brake plant are run unmodified at their pinned
boundaries. Archive scope, registry messages, exceptional rights and deadlines
are fixture laws, not characteristics of the upstream radio/robot.
"""
from functools import lru_cache
from itertools import product,combinations
from math import comb
from pathlib import Path
import json,sqlite3,subprocess as sp,sys,tempfile
from witness import stamp
ROOT=Path(__file__).resolve().parent
N=16

@lru_cache(None)
def alphabet(k):
    # Zero denotes permanently closed within the declared total allowance.
    return (None,*(sum(1<<j for j in s) for i in range(k+1)
                   for s in combinations(range(N),i)))

def encode(mode,blockers,k):
    if mode=="full":return blockers.to_bytes(2,"big")
    a=alphabet(k);i=a.index(stamp(blockers,k))
    return i.to_bytes(((len(a)-1).bit_length()+7)//8,"big")

@lru_cache(None)
def possible_masks(k,word):
    a=alphabet(k)
    return tuple(m for m in range(1<<N) if a[word]==stamp(m,k))

def permits(mode,old_bytes,installed,amended,removed):
    if old_bytes is None:return False
    if mode=="full":return int.from_bytes(old_bytes,"big")&~removed==0
    word=int.from_bytes(old_bytes,"big")
    if mode=="enumerated":
        return removed.bit_count()<=amended and all(
            mask&~removed==0 for mask in possible_masks(installed,word))
    s=alphabet(installed)[word]
    # A preserved certificate is indexed by the original *total* envelope.
    # Enlarging it may still be safe for a known small set; the remainder
    # code cannot be expanded without a separately qualified observation.
    return s is not None and s&~removed==0 and removed.bit_count()<=amended

def plant(db,*args):
    p=sp.run([sys.executable,"-B",str(ROOT/"source/plant.py"),str(db),*map(str,args)],
             check=True,capture_output=True,text=True)
    return json.loads(p.stdout)

class Radio:
    def __init__(self,exe,cap):
        self.proc=sp.Popen([exe,str(cap)],stdin=sp.PIPE,stdout=sp.PIPE,text=True)
        self.trace=[]
    def send(self,t,src,dst,payload,lost=False):
        val=payload.hex()
        print(t,src,dst,val,int(lost),file=self.proc.stdin,flush=True)
        q,tx,rx=self.proc.stdout.readline().split()
        self.trace.append((t,src,dst,val,lost,q,int(tx),int(rx)))
        assert q in ("-",val)
        return None if q=="-" else bytes.fromhex(q)
    def close(self):
        self.proc.stdin.close()
        assert self.proc.wait(timeout=4)==0
        self.proc.stdout.close()

def run(exe,mode,k,extra,cap,isolate,support,last,scenario):
    with tempfile.TemporaryDirectory() as td:
        td=Path(td)
        with sqlite3.connect(td/"publisher.db") as w:
            w.executescript("CREATE TABLE veto(atom INTEGER PRIMARY KEY);")
            w.executemany("INSERT INTO veto VALUES(?)",((j,) for j in range(N) if support&(1<<j)))
            production=sum(1<<j for j, in w.execute("SELECT atom FROM veto"))
            encoded=encode(mode,production,k)
        dbpath=td/"receiver.db"
        def open_db():return sqlite3.connect(dbpath)
        with open_db() as r:
            r.executescript("""
              CREATE TABLE archive (bytes BLOB);
              CREATE TABLE recognized (source PRIMARY KEY, atom INTEGER UNIQUE, cut REAL);
              CREATE TABLE duty (name PRIMARY KEY, status);
              CREATE TABLE agenda (budget, pin);
              CREATE TABLE handoff(slot INTEGER PRIMARY KEY, successor TEXT);
              CREATE TABLE receipt(slot INTEGER PRIMARY KEY, actor TEXT, speeds TEXT);
              CREATE TABLE follow(key INTEGER PRIMARY KEY, actor TEXT);
              INSERT INTO handoff VALUES(1,'original');
              INSERT INTO duty VALUES('older','owed'),('diagnostic','owed'),('delegated','owed'),
                                      ('brake','owed'),('follow','owed');
            """)
            r.execute("INSERT INTO agenda VALUES(?,?)",(k,k))
        p=td/"plant.db"
        assert plant(p,"start")=="ready"
        n=Radio(exe,cap)
        try:
            assert n.send(.0625,"Q","Base",b"owed")==b"owed"
            assert n.send(.125,"Side","Far",b"side")==b"side"
            old=n.send(.25,"P","Private" if isolate else "Base",encoded)
            with open_db() as r:
                r.execute("UPDATE duty SET status='done' WHERE name IN ('older','diagnostic')")
                if old is not None:r.execute("INSERT INTO archive VALUES(?)",(old,))
            # The first actual formation command precedes later amendments.
            assert plant(p,"apply",0,0,1,0,"direct")==[0,1,1,1]
            # Sender/atom/cut are deliberately typed. A missed announcement
            # neither retires the atom at the writer nor consumes amendment budget.
            def register(from_,i,t,loss=False):
                data=n.send(t,from_,"Base",bytes([i]),loss)
                if data is None:return
                assert data==bytes([i])
                with open_db() as r:
                    b,=r.execute("SELECT budget FROM agenda").fetchone()
                    z,=r.execute("SELECT count(*) FROM recognized").fetchone()
                    if z<b:r.execute("INSERT INTO recognized VALUES(?,?,?)",(from_,i,t))
            register("A",0,1.5)
            # A newly admitted charter renews the allowance before the
            # second scheduled source retirement, with no rewrite of archive.
            if extra:
                with open_db() as r:r.execute("UPDATE agenda SET budget=2")
            # Real durable reopen of coordinator state, distinct plant store.
            if last is not None:register(("B","C")[last==2],last,1.75,scenario=="lost")
            with open_db() as r:
                b,pin=r.execute("SELECT budget,pin FROM agenda").fetchone()
                es=tuple(r.execute("SELECT atom FROM recognized ORDER BY cut"))
                removed=sum(1<<j for j, in es)
                blob=r.execute("SELECT bytes FROM archive").fetchone()
                use=permits(mode,blob[0] if blob else None,pin,b,removed)
                dispatch=use and scenario!="veto"
            # No unmodeled owner amendment between this serialized cut and
            # effect. Independently authorized emergency stops if delegation
            # cannot be certified; we never credit that as delegated work.
            assert plant(p,"replace",len(es)+1,1)=="replaced"
            result=plant(p,"apply",1,len(es)+1,-1,0,"direct")
            assert result==[0,0,2,2]
            with open_db() as r:
                actor="delegated" if dispatch else "emergency"
                assert r.execute("UPDATE duty SET status=? WHERE name='brake'",(actor,)).rowcount==1
                r.execute("INSERT INTO receipt VALUES(1,?,?)",(actor,json.dumps(result)))
                if dispatch:
                    r.execute("UPDATE duty SET status='done' WHERE name='delegated'")
                    r.execute("UPDATE handoff SET successor='new' WHERE slot=1")
            def follow(actor):
                with open_db() as r:
                    statement="""INSERT OR IGNORE INTO follow
                       SELECT 1, successor FROM handoff JOIN receipt USING(slot)
                       WHERE successor=? AND receipt.actor='delegated'"""
                    if r.execute(statement,(actor,)).rowcount:
                        r.execute("UPDATE duty SET status='done' WHERE name='follow'")
            follow("original");follow("new")
            with open_db() as r:
                actual=dict(r.execute("SELECT * FROM duty"))
                assert r.execute("SELECT actor FROM follow").fetchall()==([("new",)] if dispatch else [])
            assert actual["older"]==actual["diagnostic"]=="done"
            assert actual["delegated"]==actual["follow"]==("done" if dispatch else "owed")
            assert len(plant(p,"evaluate")[1])==2
            if dispatch:assert not support&~removed
            return dispatch,old is not None,removed,tuple(n.trace)
        finally:n.close()

def main(exe):
    assert [len(alphabet(k)) for k in range(4)]==[2,18,138,698]
    assert sum(comb(N,k) for k in range(3))+1==138
    witnesses=0
    for mode,k,extra,cap,isolate,input_mask,last in product(
       ("compressed","full"),(1,2),(0,1),(5,6),(0,1),(3,5),(1,2)):
        r,got,removed,tr=run(exe,mode,k,extra,cap,isolate,input_mask,last,"ok")
        expect_got=(isolate or cap==6 or mode=="compressed")
        two=k==2 or extra
        assert removed==(1+(1<<last if two else 0))
        robust=(mode=="full" or k==2)
        assert got==bool(expect_got)
        assert r==bool(expect_got and two and robust and input_mask==removed)
        if mode=="compressed":
            control=run(exe,"enumerated",k,extra,cap,isolate,input_mask,last,"ok")
            assert control==(r,got,removed,tr)
            witnesses+=1
        witnesses+=1
    for variant in ("lost","veto"):
        r,got,removed,tr=run(exe,"compressed",2,0,5,0,3,1,variant)
        assert got and not r and removed==(1 if variant=="lost" else 3)
        witnesses+=1
    # Same stamps and actual amended transcript: different voluntary outcomes.
    a=run(exe,"compressed",1,1,5,0,3,1,"ok")
    c=run(exe,"compressed",1,1,5,0,5,1,"ok")
    assert a==c and not a[0]
    # Sized for total two changes, a single captured byte distinguishes the same pair.
    a=run(exe,"compressed",2,0,5,0,3,1,"ok")
    c=run(exe,"compressed",2,0,5,0,5,1,"ok")
    assert a[0] and not c[0] and a[1] and c[1]
    # The above calls recheck four already counted histories.
    print(f"{witnesses} joined native paths, including erased retirement delivery and nonwaivable veto")
    print("two total named retirements: 138 exact symbols fit one byte; two raw bytes do not fit after the four-byte older receipt")
    print("renewed one-retirement allowance does not renew the missing evidence; safe emergency brake still settles")
    print("same-information exhaustive enumeration with the same wire code matches exactly")

if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
