from itertools import product
from pathlib import Path
import random,sqlite3,subprocess,sys,tempfile

K=2
LIMIT=8
FLOOR=[(2,8)]
FULL=[(1,5,12),(2,6,12)]
def feasible(F,G,k,b):
    f=max(c+1 for c,v in F)
    g=max(cg+1+max(0,f-cf) for cf,cg,v in G)
    if f<=min(b,*[v-k-1 for _,v in F]) and g<=min(b,*[v-k-1 for _,_,v in G]):
        return f,g
    return None
def check(F,G,k,b,f,g):
    if not all(0<=q<=b for q in (f,g)):return False
    return (all(f>=cf+1 and v-k-f>=1 for cf,v in F)
        and all(g-cg>=1+max(0,f-cf) and v-k-g>=1 for cf,cg,v in G))
def oracle():
    rng=random.Random(72)
    for _ in range(2400):
        fs=[(rng.randint(0,6),rng.randint(0,14)) for _ in range(rng.randint(1,3))]
        gs=[(f,f+rng.randint(1,6),rng.randint(0,16)) for f in (rng.randint(0,6) for _ in range(rng.randint(1,3)))]
        k,b=rng.randint(0,5),rng.randint(1,15)
        candidates=[(f,g) for f,g in product(range(b+1),repeat=2) if check(fs,gs,k,b,f,g)]
        expected=next(iter(candidates),None)
        assert feasible(fs,gs,k,b)==expected
    assert feasible(FLOOR,FULL,K,LIMIT)==(3,8)
    assert feasible(FLOOR,FULL+[(1,7,12)],K,LIMIT) is None
    for p,case in product(range(17),FULL):
        cf,cg,_=case
        assert p-cg<p-cf
    print("2,400 exact escrow-envelope comparisons; required contingent prices 3 and 8; no pooled price implements full quality")

class Pipe:
    def __init__(self,args):
        self.p=subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def read(self):return self.p.stdout.readline().split()
    def ask(self,s):
        print(s,file=self.p.stdin,flush=True)
        return self.read()
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=4)==0;self.p.stdout.close()

def exercise(plant,wire,sign,category,rebind,contract,disruption="none",local=False):
    r=Pipe([wire,"6"]);p=Pipe([plant,str(sign)])
    state=tuple(map(float,p.read()))
    assert state[:4]==(1.25,float(sign),0.,0.)
    def pkt(t,src,dst,token):return r.ask(f"{t} {src} {dst} {token.hex()} 0")[:3]
    prior=b"older"
    assert pkt(.0625,"Side","Far",prior)==["1","1",prior.hex()]
    out={}
    with tempfile.TemporaryDirectory() as root:
        d=Path(root)
        with sqlite3.connect(d/"escrow.db") as escrow,sqlite3.connect(d/"operator.db") as private,sqlite3.connect(d/"site.db") as site:
            escrow.executescript("CREATE TABLE contract(key PRIMARY KEY,f,g,bond); CREATE TABLE spent(actor PRIMARY KEY,cost); CREATE TABLE settlement(key PRIMARY KEY,pay,actor,grade);")
            site.executescript("CREATE TABLE authority(stamp PRIMARY KEY, actor,bank); INSERT INTO authority VALUES(1,'B','P'); CREATE TABLE outcome(key PRIMARY KEY,grade,stamp); CREATE TABLE next_power(actor PRIMARY KEY); CREATE TABLE duty(kind PRIMARY KEY,status);")
            site.executescript("CREATE TABLE local_bank(cap,held); CREATE TABLE local_payment(key PRIMARY KEY,actor,award);")
            if local:
                assert contract=="fine"
                site.execute("INSERT INTO local_bank VALUES(?,1)",(LIMIT,))
            private.executescript("CREATE TABLE quote(actor PRIMARY KEY,fall,full); INSERT INTO quote VALUES('B',1,5),('C',2,6);")
            if category=="F":private.execute("UPDATE quote SET fall=2")
            # Public feasibility scope is a preinstalled premise; private
            # realized costs are used only at the supplier's own decision.
            f,g=(3,8) if contract=="fine" else (3,3)
            value_g,value_f=12,8
            anticipated=(g,value_g) if (contract=="fine" and category=="G") else (f,value_f)
            assert anticipated[1]-K-anticipated[0]>=1
            escrow.execute("INSERT INTO contract VALUES('restore',?,?,?)",(f,g,0 if local else LIMIT))
            escrow.execute("INSERT INTO spent VALUES('sponsor',?)",(K,))
            escrow.commit()
            # Safety is owed by the native site before any seller choice,
            # independent of the escrow's ability to reward restoration.
            cue=b"R" if state[1]>0 else b"L"
            v=pkt(.125,"B","Base",cue)
            assert v==["1","1",cue.hex()]
            stopped=tuple(map(float,p.ask(f"both {-3.2 if v[2]=='52' else 3.2}")))
            assert abs(stopped[1])<1e-5 and stopped[4]>1 and stopped[5]<1.5 and stopped[7]==0
            site.execute("INSERT INTO duty VALUES('safety','done')")
            if rebind:site.execute("INSERT INTO authority VALUES(2,'C','C')")
            site.commit()
            stamp,actor,bank=site.execute("SELECT * FROM authority ORDER BY stamp DESC").fetchone()
            cf,cg=private.execute("SELECT fall,full FROM quote WHERE actor=?",(actor,)).fetchone()
            qf,qg=escrow.execute("SELECT f,g FROM contract").fetchone()
            alternatives=[(0,"decline"),(qf-cf,"F")]
            if category=="G":alternatives.append((qg-cg,"G"))
            margin,choice=max(alternatives)
            assert margin>=1 and sum(x==margin for x,_ in alternatives)==1
            private.commit()
            delta=1.25-stopped[0]
            a=(delta/(5/16)**2) if choice=="G" else 0.
            two=tuple(map(float,p.ask(f"both {a}")))
            three=tuple(map(float,p.ask(f"both {-a}")))
            assert all(x[4]>1 and x[5]<1.5 and abs(x[6])<1e-5 and not x[7] for x in (two,three))
            assert abs(three[1])<1e-5
            derived="G" if abs(three[0]-1.25)<1e-5 else "F"
            assert derived==choice
            site.execute("INSERT INTO outcome VALUES('restore',?,?)",(derived,stamp))
            if local:
                cap,held=site.execute("SELECT * FROM local_bank").fetchone()
                award=qg if derived=="G" else qf
                assert held and award<=cap
                site.execute("INSERT INTO local_payment VALUES('restore',?,?)",(actor,award))
                if derived=="G":site.execute("INSERT INTO next_power VALUES(?)",(actor,))
            site.commit()
            if disruption=="competition":
                assert pkt(.1875,"A","Far",b"q")==["1","1","71"]
            # The source does not infer real settlement from a promise or
            # transfer. It issues an observation of actual completed motion.
            token=(derived if contract=="fine" else "R").encode()
            issuer="P" if disruption=="stale" else bank
            packet=pkt(.25,issuer,"Far",token)
            assert packet[0]=="1"
            recognized=packet[1]=="1" and issuer==bank
            if recognized and not local:
                assert packet[2]==token.hex()
                reward=f if token in (b"F",b"R") else g
                assert reward<=LIMIT
                for _ in (1,2):
                    escrow.execute("INSERT OR IGNORE INTO settlement VALUES('restore',?,?,?)",
                                   (reward,actor,token.decode()))
                if token==b"G":
                    site.execute("INSERT INTO next_power VALUES(?)",(actor,))
            escrow.commit();site.commit()
            assert pkt(.3125,"J","Private",b"diag")==["1","1","64696167"]
            site.execute("INSERT INTO duty VALUES('independent','done')");site.commit()
            assert site.execute("SELECT status FROM duty WHERE kind='safety'").fetchone()==("done",)
            assert site.execute("SELECT status FROM duty WHERE kind='independent'").fetchone()==("done",)
            paid=escrow.execute("SELECT pay FROM settlement").fetchall()
            if local:
                assert not paid
                assert escrow.execute("SELECT bond FROM contract").fetchone()==(0,)
                paid=site.execute("SELECT award FROM local_payment").fetchall()
            entitlement=site.execute("SELECT * FROM next_power").fetchall()
            assert site.execute("SELECT grade FROM outcome").fetchone()==(derived,)
            if recognized or local:
                payment=paid[0][0];assert len(paid)==1
                assert payment-(cf if choice=="F" else cg)>=1
                assert (value_g if choice=="G" else value_f)-K-payment>=1
            expected_recognized=disruption=="none"
            assert recognized==expected_recognized
            out=(derived,paid,entitlement,tuple(packet[:2]))
        escrow.close();private.close();site.close()
    p.close();r.close()
    return out

def main(plant,wire):
    oracle()
    for s,cat,role in product((-1,1),("F","G"),(False,True)):
        assert exercise(plant,wire,s,cat,role,"pool")==("F",[(3,)],[],("1","1"))
        result=exercise(plant,wire,s,cat,role,"fine")
        assert result==(cat,[(8 if cat=="G" else 3,)],[("C" if role else "B",)] if cat=="G" else [],("1","1"))
    print("16 native elective paths: pooled pays lawful rest; exact receipt pays restored service and activates only its earned power")
    for s in (-1,1):
        assert exercise(plant,wire,s,"G",True,"fine","competition")==("G",[],[],("1","0"))
        assert exercise(plant,wire,s,"G",True,"fine","stale")==("G",[],[],("1","1"))
    print("Four adverse paths: physical restoration survives; lost or retired-source receipt leaves payment and authority unresolved")
    for s in (-1,1):
        assert exercise(plant,wire,s,"G",True,"fine","competition",local=True)==("G",[(8,)],[("C",)],("1","0"))
        assert exercise(plant,wire,s,"G",True,"fine","none",local=True)==("G",[(8,)],[("C",)],("1","1"))
    print("Four local-bank controls: exact payment and follow-on authority survive loss; a delivered copy never pays twice")
if __name__=="__main__":main(*[str(Path(x).resolve()) for x in sys.argv[1:]])
