from itertools import product
from pathlib import Path
import random,sqlite3,subprocess,sys,tempfile

def min_schedule(c1,c2s,value,prep,cap):
    p1=c1+1;p2=max(c2s)+1
    return (p1,p2) if p1+p2<=cap and value-prep-p1-p2>=1 else None

def check():
    q=random.Random(5)
    for _ in range(1800):
        a=q.randrange(6);t=(q.randrange(6),q.randrange(6))
        v,k,b=q.randrange(8,18),q.randrange(5),q.randrange(1,14)
        candidates=[(p,r) for p,r in product(range(b+1),repeat=2)
                    if p-a>=1 and r-max(t)>=1 and p+r<=b and v-k-p-r>=1]
        assert min_schedule(a,t,v,k,b)==next(iter(candidates),None)
    assert min_schedule(4,(2,3),14,2,9)==(5,4)
    assert min_schedule(4,(2,3),14,2,8) is None
    print("1,800 exact payoff comparisons; two-stage minimum 5+4; terminal-only under possible replacement fails")
class Pipe:
    def __init__(self,argv):
        self.p=subprocess.Popen(argv,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def get(self):return self.p.stdout.readline().split()
    def ask(self,inp):
        print(inp,file=self.p.stdin,flush=True);return self.get()
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=4)==0;self.p.stdout.close()

def native(plant,radio,v,law,replace,coalesce=False,stop_available=True,alternate=False):
    p=Pipe([plant,str(v)]);r=Pipe([radio,"6"])
    start=tuple(map(float,p.get()))
    assert start[:4]==(1.25,float(v),0.,0.)
    occupancy={}
    def send(t,a,b,token):
        frames=r.ask(f"{t} {a} {b} {token.hex()} 0")
        occupancy[b]=int(frames[4]) # qualified fixture-local receiver debit
        return frames[:3]
    def phase(a):return tuple(map(float,p.ask(f"both {a}")))
    value=b"older"
    assert send(.0625,"Side","Base",value)==["1","1",value.hex()]
    assert send(.09375,"J","Far",value)==["1","1",value.hex()]
    checkpoint=phase(-3.2 if start[1]>0 else 3.2)
    assert abs(checkpoint[1])<1e-5
    with tempfile.TemporaryDirectory() as root:
        place=Path(root)
        with sqlite3.connect(place/"plant.db") as site,sqlite3.connect(place/"bank.db") as bank:
            site.executescript("""
               CREATE TABLE authority(epoch PRIMARY KEY,actor,receiver,backup);
               INSERT INTO authority VALUES(1,'B','Far',NULL);
               CREATE TABLE consumption(leg PRIMARY KEY,actor,epoch);
               CREATE TABLE duty(name PRIMARY KEY,status);
               CREATE TABLE next_power(actor PRIMARY KEY);
            """)
            bank.executescript("""
               CREATE TABLE earned(leg PRIMARY KEY,actor,amount,epoch);
               CREATE TABLE settlement(leg PRIMARY KEY,actor,amount);
               CREATE TABLE prep(cost);
            """)
            site.execute("INSERT INTO duty VALUES('mandatory-brake','done')")
            # Terminal-only promises credit to the final supplier; the
            # first worker can incur its cost and then be retired.
            if law=="staged":
                transfer=min_schedule(4,(2,3),14,2,9)
                earliest=transfer[0] if transfer and occupancy["Base"]<6 else 0
            else:
                # No current-actor terminal-only promise to B when the
                # admissible future owner can differ.
                earliest=9-2 if law=="terminal-fixed" else 0
            opted=earliest-4>=1 and stop_available
            if opted:bank.execute("INSERT INTO prep VALUES(2)")
            d=(1.25-checkpoint[0])/(5/16)**2 if opted else 0
            mid=phase(d)
            if opted:
                site.execute("INSERT INTO consumption VALUES(1,'B',1)");site.commit()
                if law=="staged":
                    a=send(.125,"B","Base",b"1")
                    assert a==["1","1","31"]
                    bank.execute("INSERT INTO earned VALUES(1,'B',5,1)")
                    bank.commit()
            if replace and opted:
                site.execute("INSERT INTO authority VALUES(2,'C',?,?)",("Base" if coalesce else "Far","Far" if alternate else None))
                site.commit()
            ts,actor,beta,spare=site.execute("SELECT * FROM authority ORDER BY epoch DESC LIMIT 1").fetchone()
            if occupancy[beta]>=6 and spare is not None:
                beta=spare

            # An independent preauthorized stop is available if the
            # optional second actor cannot bear the current unpaid cost.
            # The actor can read its qualified, registered bank and last
            # real debit in the same native window, not a hidden case flag.
            cap_ok=occupancy[beta]<6
            pay2=(4 if law=="staged" else 9) if cap_ok else 0
            cost2=2 if actor=="B" else 3
            willing=opted and pay2-cost2>=1
            last=phase(-d)
            if willing:
                assert ts==(2 if replace else 1)
                site.execute("INSERT INTO consumption VALUES(2,?,?)",(actor,ts));site.commit()
                token=b"2"
                got=send(.15625,actor,beta,token)
                assert got==["1","1","32"]
                bank.execute("INSERT INTO earned VALUES(2,?,?,?)",(actor,4 if law=="staged" else 9,ts))
                site.execute("INSERT INTO next_power VALUES(?)",(actor,))
            elif opted:
                site.execute("INSERT INTO consumption VALUES(2,'backstop',0)")
                assert coalesce
                # Hypothetical charged request to the narrowed bank
                # cannot be recognized as a voluntarily enacted effect.
                got=send(.15625,actor,beta,b"?")
                assert got==["1","0","-"]
            for _ in (1,2):
                bank.execute("INSERT OR IGNORE INTO settlement SELECT leg,actor,amount FROM earned")
            bank.commit();site.commit()
            # Historical first award does not issue a retired actor a
            # present right. Check payable identities separately.
            paid=bank.execute("SELECT actor,amount FROM settlement ORDER BY leg").fetchall()
            assert sum(p for _,p in paid)<=9
            right=site.execute("SELECT * FROM next_power").fetchall()
            assert send(.25,"A","Private",b"diag")==["1","1","64696167"]
            site.execute("INSERT INTO duty VALUES('independent','done')")
            site.execute("INSERT INTO duty VALUES('named-restore',?)",("done" if willing else "owed",))
            site.commit()
            assert site.execute("SELECT count(*) FROM duty WHERE status='done'").fetchone()==(3 if willing else 2,)
            assert all(s[4]>1 and s[5]<1.5 and abs(s[6])<1e-5 and not s[7] for s in (checkpoint,mid,last))
            assert abs(last[1])<1e-5
            full=abs(last[0]-1.25)<1e-5
            assert full==opted
        site.close();bank.close()
    p.close();r.close()
    return full,paid,right,(checkpoint,mid,last)

def main(plant,radio):
    check()
    for v in (-1,1):
        locked=native(plant,radio,v,"terminal-fixed",False)
        assert locked[:3]==(True,[("B",9)],[("B",)])
        assert native(plant,radio,v,"terminal-open",True)[:3]==(False,[],[])
        assert native(plant,radio,v,"staged",False)[:3]==(True,[("B",5),("B",4)],[("B",)])
        old=native(plant,radio,v,"staged",True)
        assert old[:3]==(True,[("B",5),("C",4)],[("C",)])
        shared=native(plant,radio,v,"staged",True,coalesce=True)
        assert shared[:3]==(True,[("B",5)],[])
        rescued=native(plant,radio,v,"staged",True,coalesce=True,alternate=True)
        assert rescued[:3]==(True,[("B",5),("C",4)],[("C",)])
        assert old[3]==shared[3]==rescued[3] # individual plant effects are identical
        assert native(plant,radio,v,"staged",True,stop_available=False)[:3]==(False,[],[])
    print("Fourteen native paths; authorized alternate bank restores voluntary effort without erasing the old award or protected stop")
    print("Physical traces can coincide with and without the named second award and usable next power")
if __name__=="__main__":main(*[str(Path(x).resolve()) for x in sys.argv[1:]])
