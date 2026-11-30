"""A scoped late payload-size change uses retained signed support, not old scalars."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from itertools import product
import sys,sqlite3
from frontier import summary,val,simulate,project,projected_value
from radio_io import Radio

HERE=Path(__file__).resolve().parent
D={0,1};R={2}
# Event 0 is the earlier-order named debit, event 1's payload may be revised;
# the two original surviving schedules differ in which debit occurs first.
WORD=((0,2,1),(1,2,0))
V0=(1,1,2)
FRAME=[summary((w,),D,R) for w in WORD]
BOTH=summary(WORD,D,R)
AUTHORED={0:1,1:1,2:2}
SMALL=tuple(project(f,{1},AUTHORED) for f in (*FRAME,BOTH))
def read(db):
    with sqlite3.connect(db) as c:return c.execute("select * from bank").fetchone()

def revise(db,size):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        assert not c.execute("select held from bank").fetchone()[0]
        if size.startswith("kind:"):
            c.execute("update bank set schedule=?",(int(size.split(":")[1]),))
        else:c.execute("update bank set bytes=?,generation=generation+1",(int(size),))

def earn():
    # Pinned work source: independently measured outputs of two
    # regenerative arms in the fixture. One unit per qualified arm.
    total=0
    for i in range(2):
        v,x,work,offered,impulse=map(float,check_output([HERE/"plant","recuperate"],text=True).split())
        assert (v,work,offered,impulse)==(0,1,1,2)
        total+=int(offered)
    return total

def reserve(plan,q,cap,sizes,direct):
    if not direct:return projected_value(plan,D,R,AUTHORED,{1:sizes[1]},q,cap)
    values=[simulate(w,D,sizes,q,cap) for w in plan]
    return None if None in values else min(values)

def bind(db,s):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        now=c.execute("select * from bank").fetchone()
        if now!=s:return False
        c.execute("update bank set held=1")
        return True

def exercise(cap,kind,size,supply,changed,direct,real=0,structural=False,requalify=False):
    with TemporaryDirectory() as tmp:
        db=Path(tmp)/"bank";r=Radio(8)
        with sqlite3.connect(db) as c:
            c.execute("create table bank(q int,capacity int,bytes int,generation int,held int,schedule int)")
            c.execute("insert into bank values (?,?,1,0,0,?)",(cap,cap,kind))
        call=[sys.executable,"-B",str(HERE/"live.py"),str(db)]
        try:
            # An earlier shared physical cost has already happened. The
            # authoritative payload revision can't return that debit.
            pre=r.send("0.125","C","J",b"O",True)
            assert pre[:3]==(1,0,None)
            with sqlite3.connect(db) as c:c.execute("update bank set q=q-1")
            check_output([*call,str(size)])
            s=read(db)
            if changed:check_output([*call,"2" if size==1 else "1"])
            if structural:check_output([*call,"kind:"+str((kind+1)%3)])
            typ=kind
            def fit(row,typ):
                q,k,b,_,_,_=row
                model=(WORD if typ==2 else (WORD[typ],)) if direct else SMALL[typ]
                return reserve(model,q,k,(1,b,2),direct)
            if supply:
                # Explicit separately qualified independent credit, two
                # measured joules offered/one spare when clipped at cap.
                offered=earn()
                with sqlite3.connect(db) as c:c.execute("update bank set q=min(capacity,q+?)",(offered,))
                if not changed and not structural:s=read(db)
            if requalify:
                s=read(db);typ=s[-1]
            fitvalue=fit(s,typ)
            outcome="matched" if fitvalue is not None and bind(db,s) else "owed"
            # When the source can choose either original order, this test
            # enumerates separate arms outside the dispatch method.
            if outcome=="matched":
                for j,i in enumerate(WORD[typ if typ<2 else real],2):
                    with sqlite3.connect(db) as c:
                        c.execute("begin immediate")
                        q,k,b,g,h,m=c.execute("select * from bank").fetchone()
                        assert h and g==s[3] and m==typ
                        if i in D:
                            body=b"A" if i==0 else b"B"*b
                            assert q>=len(body)
                            served=r.send(str(j/8),"A" if i==0 else "B","J",body)
                            assert served[:3]==(1,1,body);new=q-len(body)
                        else:new=min(k,q+earn())
                        c.execute("update bank set q=?",(new,))
                z=read(db)[0]
                assert z>=fitvalue
                if typ<2:assert z==fitvalue
            assert r.send("0.75","Side","Far",b"G")[:3]==(1,1,b"G")
            return outcome,read(db),tuple(r.tape)
        finally:r.close()

def main():
    # Exact old scalar transfer functions agree at all admitted x,C.
    for c in range(1,8):
        for x in range(c+1):
            assert val(FRAME[0],D,R,V0,x,c)==val(FRAME[1],D,R,V0,x,c)
    assert val(FRAME[0],D,R,(1,2,2),1,2)==0
    assert val(FRAME[1],D,R,(1,2,2),1,2) is None
    n=0
    for cap,kind,sz,spare,late in product((2,3),range(3),(1,2),range(2),range(2)):
        for real in range(2 if kind==2 else 1):
            q=exercise(cap,kind,sz,spare,late,False,real)
            assert q==exercise(cap,kind,sz,spare,late,True,real);n+=2
            should=not late and (cap==3 or kind==0 or sz==1 or spare)
            assert q[0]==("matched" if should else "owed")
    for extra,fresh in product((False,True),repeat=2):
        z=exercise(2,0,2,extra,False,False,structural=True,requalify=fresh)
        assert z==exercise(2,0,2,extra,False,True,structural=True,requalify=fresh)
        assert z[0]==("matched" if fresh and extra else "owed")
        n+=2
    print(n,"native typed amount rebind traces and exact direct controls")
    print("equal old scalar guarantees diverge after an authorized size change")
    print("reserve already spent stays spent; an actually supplied credit or eligible order can restore the duty")
    print("changed order requires a fresh qualified support, not merely a magnitude revision")
if __name__=="__main__":
    if len(sys.argv)>1:revise(sys.argv[1],sys.argv[2])
    else:main()
