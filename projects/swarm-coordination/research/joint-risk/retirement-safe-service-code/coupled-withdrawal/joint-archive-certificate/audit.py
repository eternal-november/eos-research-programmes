from itertools import product
from pathlib import Path
import random, sqlite3, subprocess, sys, tempfile

C=(0,1,0,1,2)
def encode(w,paired):
    digits=[];n=len(w)
    if paired:
        digits=[((w[i]+2*w[i+1])%5,5) for i in range(0,n-1,2)]
        if n%2:digits.append((C[w[-1]],3))
    else:digits=[(C[x],3) for x in w]
    x=0
    for k,b in digits:x=x*b+k
    return x
def width(n,paired):
    m=5**(n//2)*3**(n%2) if paired else 3**n
    return ((m-1).bit_length()+7)//8
def decode(value,j,paired):
    # Decode using only the event-conditioned alternatives, never old truth.
    n=len(j)
    bases=([5]*(n//2)+[3]*(n%2)) if paired else [3]*n
    D=[]
    for b in reversed(bases):
        value,d=divmod(value,b);D.append(d)
    assert value==0
    out=[];i=0
    for b,d in zip(bases,reversed(D)):
        x=((j[i]-1)%5,j[i])
        if b==3:
            z=[v for v in x if C[v]==d]
            assert len(z)==1
            out.append(z[0]);i+=1
        else:
            y=((j[i+1]-1)%5,j[i+1])
            z=[(u,v) for u,v in product(x,y) if (u+2*v)%5==d]
            assert len(z)==1
            out.extend(z[0]);i+=2
    return tuple(out)

def radio(exe,tag,cap):
    messages=[b"older",tag,b"diag"]
    endpoints=[("Side","Far"),("P","Far"),("J","Private")]
    rows=[f"{(i+1)/16:.4f} {s} {t} {v.hex()} 0" for i,((s,t),v) in enumerate(zip(endpoints,messages)) if v]
    rs=subprocess.run([exe,str(cap)],input="\n".join(rows)+"\n",text=True,capture_output=True,check=True).stdout.splitlines()
    assert len(rs)==len(rows)
    assert rs[0].split()[:3]==["1","1",b"older".hex()]
    assert rs[-1].split()[:3]==["1","1",b"diag".hex()]
    return tuple(rs[1].split()[:3]) if tag else None

def execute(exe,word,observed,paired,cap,revoked=False):
    n=len(word)
    data=None if paired is None else encode(word,paired).to_bytes(width(n,paired),"big")
    wire=radio(exe,data,cap)
    with tempfile.TemporaryDirectory() as d:
        file=Path(d)/"effects.db"
        with sqlite3.connect(file) as db:
            db.executescript("CREATE TABLE notice(dim PRIMARY KEY,event); CREATE TABLE cert(label); CREATE TABLE effect(dim,leg,slot,PRIMARY KEY(dim,leg),UNIQUE(dim,slot)); CREATE TABLE separate(done PRIMARY KEY); CREATE TABLE authority(held); INSERT INTO authority VALUES(1);")
            # Event removes slot j+2, outside the two potential exposure sets.
            # Its qualified source law also narrows those sets to j-1 and j.
            db.executemany("INSERT INTO notice VALUES(?,?)",tuple((i,(j+2)%5) for i,j in enumerate(observed)))
            if wire and wire[1]=="1":
                db.execute("INSERT INTO cert VALUES(?)",(int(wire[2],16),))
            rows=db.execute("SELECT dim,event FROM notice ORDER BY dim").fetchall()
            local=tuple((t-2)%5 for _,t in rows)
            assert len(local)==n
            for i,j in enumerate(local):
                db.execute("INSERT INTO effect VALUES(?,1,?)",(i,j))
            db.execute("INSERT INTO separate VALUES('maintenance')")
            db.commit()
            if revoked:db.execute("UPDATE authority SET held=0");db.commit()
        # Do not carry an in-memory effect or knowledge across handle renewal.
        db.close()
        db=sqlite3.connect(file)
        rows=db.execute("SELECT dim,slot FROM effect WHERE leg=1 ORDER BY dim").fetchall()
        local=tuple(j for _,j in rows)
        assert len(local)==n
        rec=db.execute("SELECT label FROM cert").fetchone()
        held=db.execute("SELECT held FROM authority").fetchone()==(1,)
        if rec and held:
            cert=decode(rec[0],local,paired)
            for i,(j,s) in enumerate(zip(local,cert)):
                candidate=(s+1)%5 if j==s else s
                assert candidate not in (j,(j+2)%5)
                db.execute("INSERT INTO effect VALUES(?,2,?)",(i,candidate))
            db.commit()
        effects=db.execute("SELECT dim,leg,slot FROM effect").fetchall()
        assert db.execute("SELECT * FROM separate").fetchall()==[("maintenance",)]
        db.close()
    # The proof evaluator may know the earlier fixed law; the writer does not.
    original={(i,x) for i,y in enumerate(word) for x in (y,(y+1)%5)}
    used={(i,x) for i,_,x in effects}
    assert len(original|used)==2*n
    assert sum(leg==1 for _,leg,_ in effects)==n
    return sum(leg==2 for _,leg,_ in effects),wire

def partial(exe,word,j,paired,cap):
    # Only the first demanded coordinate's notice is available. Both
    # words in the countermodel actually emit the same one-byte label
    # under full-vector encoding and present the same local notice.
    tag=encode(word,paired).to_bytes(width(len(word),paired),"big")
    native=radio(exe,tag,cap)
    db=sqlite3.connect(":memory:")
    db.executescript("CREATE TABLE effect(leg PRIMARY KEY,slot UNIQUE); CREATE TABLE side(done PRIMARY KEY);")
    db.execute("INSERT INTO effect VALUES(1,?)",(j,))
    db.execute("INSERT INTO side VALUES('maintenance')")
    if native[1]=="1" and not paired:
        d=int(native[2],16)//3**(len(word)-1)
        x=[v for v in ((j-1)%5,j) if C[v]==d]
        assert len(x)==1
        result=(x[0]+1)%5 if x[0]==j else x[0]
        db.execute("INSERT INTO effect VALUES(2,?)",(result,))
    # Under the paired code the collaborator's missing notice blocks
    # transport of the existing decoder; no assumed branch or refund.
    db.commit()
    out=db.execute("SELECT slot FROM effect ORDER BY leg").fetchall()
    assert all(x in (word[0],(word[0]+1)%5) for x, in out)
    assert db.execute("SELECT * FROM side").fetchall()==[("maintenance",)]
    db.close()
    return tuple(x for x, in out),native

def partner_at_use(exe,word,j,partner,receiver):
    pipe=subprocess.Popen([exe,"6"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def send(i,a,b,v):
        print(f"{i/16:.4f} {a} {b} {v.hex()} 0",file=pipe.stdin,flush=True)
        return pipe.stdout.readline().split()[:3]
    db=sqlite3.connect(":memory:")
    db.executescript("CREATE TABLE received(label); CREATE TABLE effect(leg PRIMARY KEY,slot UNIQUE); CREATE TABLE side(done PRIMARY KEY);")
    assert send(1,"Side","Far",b"older")[:2]==["1","1"]
    data=encode(word,True).to_bytes(1,"big")
    got=send(2,"P","Far",data)
    assert got[:2]==["1","1"]
    db.execute("INSERT INTO received VALUES(?)",(int(got[2],16),))
    # First effect is durable before the newly available local source sends.
    db.execute("INSERT INTO effect VALUES(1,?)",(j,))
    db.commit()
    notice=send(3,"B",receiver,bytes([partner]))
    if notice[1]=="1":
        earlier=db.execute("SELECT label FROM received").fetchone()[0]
        g=int(notice[2],16)
        q=decode(earlier//25,(j,g),True)[0]
        db.execute("INSERT INTO effect VALUES(2,?)",((q+1)%5 if q==j else q,))
        db.commit()
    assert send(4,"J","Private",b"diag")[:2]==["1","1"]
    db.execute("INSERT INTO side VALUES('maintenance')")
    db.commit()
    out=tuple(x for x, in db.execute("SELECT slot FROM effect ORDER BY leg"))
    assert set(out)<={word[0],(word[0]+1)%5}
    assert db.execute("SELECT * FROM side").fetchall()==[("maintenance",)]
    db.close()
    pipe.stdin.close()
    assert pipe.wait(timeout=4)==0
    pipe.stdout.close()
    return out,notice[:2]

def demand_bound():
    q=1;out=[]
    for _ in range(6):
        q=(5*q+1)//2
        out.append(q)
    assert out==[3,8,20,50,125,313]

def main(exe):
    for j in product(range(5),repeat=2):
        words=list(product(*[((x-1)%5,x) for x in j]))
        assert len({encode(w,True) for w in words})==4
        for w in words:assert decode(encode(w,True),j,True)==w
    # All possible simultaneous observable cuts for all six-component words.
    tests=0
    for w in product(range(5),repeat=6):
        t=encode(w,True)
        assert 0<=t<125
        for j in product(*[(x,(x+1)%5) for x in w]):
            assert decode(t,j,True)==w
            tests+=1
    assert tests==1000000
    assert 5**7>257**2
    assert (width(6,True),width(6,False),width(7,True))==(1,2,2)
    print("1,000,000 exact six-duty source cuts; optimal 125 labels, versus 729 independent-color labels")
    rng=random.Random(25)
    for _ in range(64):
        w=tuple(rng.randrange(5) for _ in range(6))
        j=tuple((x+rng.randrange(2))%5 for x in w)
        assert execute(exe,w,j,True,6)[0]==6
        s,wire=execute(exe,w,j,False,6);assert s==0 and wire[:2]==("1","0")
        assert execute(exe,w,j,False,7)[0]==6
        assert execute(exe,w,j,None,6)==(0,None)
        assert execute(exe,w,j,True,6,revoked=True)[0]==0
    for _ in range(16):
        w=tuple(rng.randrange(5) for _ in range(7))
        j=tuple((x+rng.randrange(2))%5 for x in w)
        s,wire=execute(exe,w,j,True,6);assert s==0 and wire[:2]==("1","0")
        assert execute(exe,w,j,True,7)[0]==7
    print("352 native cases; first effects and separate work persist when second effects are blocked")
    print("Seven duties: Bessel lower bound rules out one byte even with silence; 375-label construction fits two bytes")
    demand_bound()
    a=(0,0,0,0,0,0);b=(1,2,0,0,0,0)
    assert encode(a,True)==encode(b,True)
    p=[partial(exe,w,1,True,6) for w in (a,b)]
    assert p[0]==p[1] and p[0][0]==(1,) and p[0][1][:2]==("1","1")
    assert partial(exe,a,1,False,7)[0]==(1,0)
    assert partial(exe,b,1,False,7)[0]==(1,2)
    print("One requested duty, only its notice: at least 313 labels for six possible requests; four native matched controls")
    for w,g,x in ((a,0,0),(b,2,2)):
        assert partner_at_use(exe,w,1,g,"Far")==((1,),["1","0"])
        assert partner_at_use(exe,w,1,g,"Base")==((1,x),["1","1"])
    print("Paired notice after actual first effect: full old account blocks it, separate account recovers the residual")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
