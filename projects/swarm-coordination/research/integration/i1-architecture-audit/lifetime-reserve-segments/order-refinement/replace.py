"""Authoritative phase switch after two native events, not proof-side trace choice."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import sqlite3,subprocess,sys
from supported_orders import LEFT,RIGHT,W,threshold,supports
from radio_io import Radio
D=Path(__file__).resolve().parent
WORD=(LEFT,RIGHT)

def update(db,new):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        c.execute("update rule set candidate=?,version=version+1",(new,))
        # Independent writer only proposes; does not control power or mutate the bank.

def snapshot(c):
    q,cap=c.execute("select q,cap from bank").fetchone()
    version,candidate,old=c.execute("select version,candidate,active from rule").fetchone()
    done=tuple(i for i, in c.execute("select id from effects order by cut"))
    return q,cap,version,candidate,old,done

def qualified(s,direct):
    q,cap,v,new,old,done=s
    rest=WORD[new][2:]
    assert len(done)==2 and set(WORD[new][:2])==set(done)
    if direct:
        for i in rest:
            q=min(cap,q+W[i])
            if q<0:return False
        return True
    a,b,_=threshold(W,*supports((rest,)))
    return q>=a and cap>=b

def bind(db,s,direct):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        t=snapshot(c)
        if t!=s:return "stale"
        if qualified(t,direct):
            c.execute("update rule set active=candidate")
            return "installed"
        return "blocked"

def work(db,r,i,t,*,historical=False):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        q,cap,_,_,active,done=snapshot(c)
        if i in done:return "recorded" # never re-debit real radio
        if historical:assert t in (1,2)
        else:assert i==WORD[active][t-1] and t in (3,4)
        if W[i]<0:
            assert q>=-W[i]
            data=b"rA" if i==0 else b"rB"
            out=r.send(str(t/8),"A" if i==0 else "B","J",data,i==0)
            assert out[:3]==((1,0,None) if i==0 else (1,1,data))
            value=-len(data)
        else:
            z=tuple(map(float,subprocess.check_output([D/"plant","recuperate"],text=True).split()))
            assert z[0]==0 and z[2:]==(1,1,2)
            value=int(z[3])
        assert value==W[i]
        c.execute("update bank set q=?",(min(cap,q+value),))
        c.execute("insert into effects values (?,?)",(t,i))
        return "paid"

def run(cap,mode,target,race,direct):
    with TemporaryDirectory() as t:
        db=Path(t)/"phase"
        with sqlite3.connect(db) as c:
            c.executescript("create table rule(version int,candidate int,active int);create table bank(q int,cap int);"
                            "create table effects(cut int primary key,id int unique);")
            c.execute("insert into rule values (0,?,?)",(mode,mode))
            c.execute("insert into bank values (?,?)",(cap,cap))
        cmds=[sys.executable,"-B",str(D/"replace.py"),str(db)]
        r=Radio()
        try:
            for j,i in enumerate(WORD[mode][:2],1):assert work(db,r,i,j,historical=True)=="paid"
            assert work(db,r,WORD[mode][0],1,historical=True)=="recorded"
            subprocess.run([*cmds,str(target)],check=True)
            with sqlite3.connect(db) as c:s=snapshot(c)
            if race:subprocess.run([*cmds,str(mode)],check=True)
            outcome=bind(db,s,direct)
            if race:assert outcome=="stale"
            with sqlite3.connect(db) as c:f=snapshot(c)
            for j,i in enumerate(WORD[f[4]][2:],3):assert work(db,r,i,j)=="paid"
            assert r.send("0.75","Side","Far",b"G")[:3]==(1,1,b"G")
            with sqlite3.connect(db) as c:g=snapshot(c)
            return s,outcome,g,r.tape
        finally:r.close()

def main():
    n=0
    for cap,mode,target,race in product((3,4),range(2),range(2),(0,1)):
        a=run(cap,mode,target,race,False)
        assert a==run(cap,mode,target,race,True)
        ans="stale" if race else "blocked" if cap==3 and mode==1 and target==0 else "installed"
        assert a[1]==ans
        assert len(a[2][-1])==4
        n+=2
    print(n,"native branch replacement runs, actual competing writer and same-input direct check")
    print("same completed event set, but one switch refuses at cap three and succeeds at four")
if __name__=="__main__":
    if len(sys.argv)>1:update(sys.argv[1],int(sys.argv[2]))
    else:main()
