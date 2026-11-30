from itertools import product
from pathlib import Path
import random,sqlite3,subprocess,sys,tempfile

ORIGINS=((0,0),(1,0),(0,1),(3,1),(2,2),(1,3),(4,3),(3,4))
BOX=tuple(tuple((a+u)%5 for u in (0,1)) for a,b in ORIGINS)
BOY=tuple(tuple((b+u)%5 for u in (0,1)) for a,b in ORIGINS)
C=(0,1,0,1,2)

def box(x,y):
    return next(i for i,(A,B) in enumerate(zip(BOX,BOY)) if 3*x%5 in A and 3*y%5 in B)
def certify(w,cut):
    if cut is None:
        a=0
        for i in range(6):a=3*a+C[w[i]]
        return a.to_bytes(2,'big')
    a=0
    for i in range(3):
        x,y=w[2*i:2*i+2]
        if i==cut:a=a*8+box(x,y)
        else:a=a*5+(x+2*y)%5
    return a.to_bytes(1,'big')
def read(data,old,d,j,k=None):
    p=d//2
    value=int.from_bytes(data,'big')
    avail=((j-1)%5,j)
    if old is None:
        digit=value//(3**(5-d))%3
        out=[a for a in avail if C[a]==digit]
    else:
        base=8 if p==old else 5
        after=1
        for i in range(p+1,3):after*=8 if i==old else 5
        digit=value//after%base
        if p==old:
            out=[a for a in avail if 3*a%5 in (BOY if (d%2) else BOX)[digit]]
        elif k is None:return None
        else:
            other=((k-1)%5,k)
            out=[a for a,b in product(avail,other) if ((b+2*a)%5 if d%2 else (a+2*b)%5)==digit]
    assert len(out)==1
    return out[0]

def enumeration():
    cases=0
    for w in product(range(5),repeat=6):
        data=certify(w,0)
        assert 0<=data[0]<200
        for d,x in enumerate(w):
            for j in (x,(x+1)%5):
                z=w[d^1]
                partners=(None,) if d//2==0 else (z,(z+1)%5)
                for k in partners:
                    assert read(data,0,d,j,k)==x
                    cases+=1
    assert cases==312500
    return cases

def run(exe,w,d,j,k,early,actual,cap,timing):
    p=subprocess.Popen([exe,str(cap)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def send(i,a,b,payload):
        print(f'{i/16:.4f} {a} {b} {payload.hex()} 0',file=p.stdin,flush=True)
        return p.stdout.readline().split()[:3]
    with tempfile.TemporaryDirectory() as root:
        rp=Path(root)
        with sqlite3.connect(rp/'source.db') as authority,sqlite3.connect(rp/'effect.db') as writer:
            authority.execute("CREATE TABLE rule(epoch PRIMARY KEY,loss);")
            if timing=="early":
                authority.execute("INSERT INTO rule VALUES(1,?)",(actual,))
                assert early==actual
            else:authority.execute("INSERT INTO rule VALUES(0,NULL)")
            authority.commit()
            writer.executescript("CREATE TABLE archive(cut,qualification,encoded); CREATE TABLE effect(leg PRIMARY KEY,slot UNIQUE); CREATE TABLE steady(done);")
            assert send(1,'Side','Far',b'older')[:2]==['1','1']
            sent=certify(w,early)
            tag=send(2,'P','Far',sent)
            if tag[1]=='1':
                cap_scope=authority.execute('SELECT epoch,loss FROM rule ORDER BY epoch DESC LIMIT 1').fetchone()
                if timing=='early':assert cap_scope==(1,early)
                else:assert cap_scope==(0,None)
                # In the fixed-code comparison the preinstalled ordering is
                # used as encoding metadata, not asserted as current fact.
                writer.execute("INSERT INTO archive VALUES(?,?,?)",(cap_scope[0],early,bytes.fromhex(tag[2])))
                writer.commit()
            got=send(3,'B','Base',bytes([j]))
            assert got[:2]==['1','1']
            common=int(got[2],16)
            writer.execute("INSERT INTO effect VALUES(1,?)",(common,))
            writer.commit()
            if timing!='early':
                authority.execute("INSERT INTO rule VALUES(1,?)",(actual,))
                authority.commit()
            _,loss=authority.execute('SELECT epoch,loss FROM rule ORDER BY epoch DESC LIMIT 1').fetchone()
            partner=None
            if loss!=d//2:
                other=send(4,'C','Base',bytes([k]))
                assert other[:2]==['1','1']
                partner=int(other[2],16)
            archive=writer.execute('SELECT qualification,encoded FROM archive').fetchone()
            if archive:
                x=read(archive[1],archive[0],d,common,partner)
                if x is not None:
                    remainder=x if common==(x+1)%5 else (x+1)%5
                    writer.execute("INSERT INTO effect VALUES(2,?)",(remainder,))
            assert send(5,'J','Private',b'diag')[:2]==['1','1']
            writer.execute("INSERT INTO steady VALUES('maintenance')")
            writer.commit()
            result=tuple(x for x, in writer.execute("SELECT slot FROM effect ORDER BY leg"))
            assert set(result)<={w[d],(w[d]+1)%5}
            assert writer.execute("SELECT * FROM steady").fetchall()==[('maintenance',)]
        authority.close();writer.close()
    p.stdin.close()
    assert p.wait(timeout=4)==0
    p.stdout.close()
    return result,tag[:2]

def main(exe):
    print(f'{enumeration():,} exact word-demand-notice combinations; 200 labels suffice with early qualification')
    possible=1
    for _ in range(6):possible=(5*possible+1)//2
    assert possible==313
    a=(0,0,0,0,0,0); b=(0,0,1,2,0,0)
    assert certify(a,0)==certify(b,0)
    for w,partner,want in ((a,0,0),(b,2,2)):
        assert run(exe,w,2,1,partner,0,1,6,'late')==((1,),['1','1'])
        assert run(exe,w,2,1,partner,1,1,6,'early')==((1,want),['1','1'])
        assert run(exe,w,2,1,partner,None,1,6,'late')==((1,),['1','0'])
        assert run(exe,w,2,1,partner,None,1,7,'late')==((1,want),['1','1'])
    print('Same late loss and demand: old one-byte labels indistinguishable; robust two-byte code refused at six and succeeds at seven')
    rng=random.Random(7)
    paths=0
    for _ in range(8):
        w=tuple(rng.randrange(5) for _ in range(6))
        for old,now,d in product(range(3),range(3),range(6)):
            j=w[d]; k=w[d^1]
            x,tag=run(exe,w,d,j,k,old,now,6,'early' if old==now else 'late')
            assert (len(x)==2)==(now!=d//2 or old==d//2)
            assert tag==['1','1']
            paths+=1
    print(f'{paths+8} native paths; changing a different pair preserves the old demand, changing the consumed one can block it')
if __name__=='__main__':main(str(Path(sys.argv[1]).resolve()))
