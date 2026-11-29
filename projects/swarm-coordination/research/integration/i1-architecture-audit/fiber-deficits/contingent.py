"""Selected native rolling sender and old duty; separate qualified fiber source."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys
from source import Wire
from deficits import common,suffix

TRI={"W":{0,1},"X":{1,2},"Y":{2,3},"Z":{0,3}}

def install(db,bank,token,current):
    with sqlite3.connect(db) as c:
        c.executescript("""
          CREATE TABLE calibrator(epoch INTEGER, bank INTEGER, mode TEXT, current INTEGER);
          CREATE TABLE seal(epoch INTEGER, code TEXT, bank INTEGER, PRIMARY KEY(epoch,code,bank));
          CREATE TABLE closure(job TEXT PRIMARY KEY, bank INTEGER);
        """)
        c.execute("INSERT INTO calibrator VALUES(2,?,?,?)",(bank,token,current))
        c.executemany("INSERT INTO seal VALUES(2,?,?)",[(e,i) for e,S in TRI.items() for i in S])

def source(db):
    with sqlite3.connect(db) as c:
        e,b,t,q=c.execute("SELECT epoch,bank,mode,current FROM calibrator").fetchone()
        assert e==2 and c.execute("SELECT COUNT(*) FROM seal WHERE epoch=? AND code=? AND bank=?",(e,t,b)).fetchone()[0]==1
        return t if q else "R"

def receive(db,wire,p,chosen,supplied,form,flex=False):
    # The one-byte qualification request is charged at time 1
    # to the same Q sender that paid for the separately owed D.
    install(db,chosen,supplied,int(form!="retired"))
    w=Wire(wire,p+2,4,1) # recovery count p+1 after old diagnostic and query
    assert w.put(0,1,"Q","Base","D")==("Q:D",1)
    assert w.put(1,1,"Q","Base","q")==("Q:q",2)
    legal=common(4,TRI.values(),p,1-int(flex),1,int(flex))
    prefix=legal if legal is not None else tuple(0 for _ in range(p))
    a=tuple(prefix.count(i) for i in range(4))
    seen=source(db)
    sent=0
    def effect(t,b):
        nonlocal sent
        j=chr(65+sent);sent+=1
        rr,d=w.put(t,b==chosen,"Q","Bank"+str(b),j)
        assert d==2+sent
        if rr=="Q:"+j:
            with sqlite3.connect(db) as c:
                live,=c.execute("SELECT bank FROM calibrator").fetchone()
                assert live==b
                assert c.execute("INSERT OR IGNORE INTO closure VALUES(?,?)",(j,b)).rowcount
            return 1
        assert rr=="-"
        return 0
    done=sum(effect(3,b) for b in prefix)
    if form=="late":
        raw=None # The last fixed packet is committed before arrival.
    else:
        raw,_=w.put(4,form!="lost","P","Q",seen)
    available=raw is not None and raw.startswith("P:") and raw[2:] in TRI
    S=TRI[raw[2:]] if available else {0,1,2,3}
    tail=suffix(a,S,1-int(flex),1,int(flex))
    if flex:
        # This is a separately authorized late effect primitive, not
        # an observation at the earlier planner. No extra sender bytes.
        with sqlite3.connect(db) as c:
            epoch,live=c.execute("SELECT epoch,bank FROM calibrator").fetchone()
        assert epoch==2
        done+=effect(5,live)
    else:
        # Refusal means no robust target claim; best effort allowed.
        out=tail if tail is not None else (max(S),)
        done+=effect(5,out[0])
    if form=="late":assert w.put(6,1,"P","Q",seen)[0]=="P:"+seen
    w.close()
    with sqlite3.connect(db) as c:
        assert c.execute("SELECT COUNT(*) FROM closure").fetchone()[0]==done
    return legal is not None and tail is not None,done

def main(wire):
    for p,form,flex in ((2,"timely",False),(1,"timely",False),
                        (2,"lost",False),(2,"late",False),
                        (2,"retired",False),(2,"lost",True)):
        rs=[]
        for token,S in TRI.items():
            for b in sorted(S):
                with TemporaryDirectory() as tmp:
                    rs.append(receive(Path(tmp)/"owned.db",wire,p,b,token,form,flex))
        guarantee=int(flex or p==2 and form=="timely")
        if guarantee:assert all(flag and z>=1 for flag,z in rs)
        else:
            assert min(z for _,z in rs)==0
        label="joint robust admission" if guarantee else "no whole-family admission"
        print(p,form,"flexible" if flex else "rigid","native branch minimum",min(z for _,z in rs),label,"old diagnostic delivered")
if __name__=="__main__":main(sys.argv[1])
