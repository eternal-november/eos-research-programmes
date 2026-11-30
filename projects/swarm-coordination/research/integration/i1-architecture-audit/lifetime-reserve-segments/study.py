"""Attached source adapter consumes actual RF sender charges, not delivery."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import sqlite3,subprocess
from dataclasses import dataclass
from budget import *

ROOT=Path(__file__).resolve().parent
class Radio:
    def __init__(self):
        self.p=subprocess.Popen([str(ROOT/'native'),'6'],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        self.tape=[]
    def send(self,t,u,v,b,off=False):
        row=f'{t} {u} {v} {b.hex()} {int(off)}'
        print(row,file=self.p.stdin,flush=True)
        a,r,got,T,R=self.p.stdout.readline().split()
        z=(int(a),int(r),None if got=='-' else bytes.fromhex(got),int(T),int(R))
        self.tape.append((row,z));return z
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=3)==0;self.p.stdout.close()

@dataclass(frozen=True)
class Past:
    bank:str
    cut:int
    value:object

class Owner:
    """One ledger writer per actual bank. No RF rollback or global transaction."""
    def __init__(self,path,identity,initial,cap):
        self.file=path;self.identity=identity;self.initial=initial
        self.db=sqlite3.connect(path)
        self.db.execute('create table state(id text primary key,q int,C int)')
        self.db.execute('create table phase(n int primary key,t text,type text,a int,c int)')
        self.db.execute('insert into state values(?,?,?)',(identity,initial,cap))
        self.db.commit()
    def read(self):
        row=self.db.execute('select q,C from state where id=?',(self.identity,)).fetchone()
        assert row is not None
        return row
    def add(self,t,typ,a):
        q,c=self.read()
        if typ=="credit":new=min(c,q+a)
        elif typ=="cap":new=min(a,q);c=a
        else:assert typ=="debit" and q>=a;new=q-a
        with self.db:
            self.db.execute('insert into phase values((select count(*) from phase),?,?,?,?)',(t,typ,a,c))
            self.db.execute('update state set q=?,C=? where id=?',(new,c,self.identity))
    def word(self,start=0):
        return tuple((typ,x,c) if typ=="credit" else (typ,x)
          for typ,x,c in self.db.execute('select type,a,c from phase where n>=? order by n',(start,)))
    def count(self):
        return self.db.execute('select count(*) from phase').fetchone()[0]
    def export(self):
        # actual ledger source: do not assemble records by sender address
        return Past(self.identity,self.count(),summary(self.word()))
    def current(self,prefix,method):
        assert prefix.bank==self.identity
        assert 0<=prefix.cut<=self.count()
        if method=="direct":return stepwise(self.word(),self.initial)
        proof=chain(prefix.value,summary(self.word(prefix.cut)))
        assert proof is not None
        return proof.at(self.initial)
    def restart(self):
        self.db.close();self.db=sqlite3.connect(self.file)
    def attempt(self,t,tx,rx,body,r,off=False):
        need=len(body)
        if self.read()[0]<need:return None
        row=r.send(t,tx,rx,body,off)
        if row[0]:self.add(t,'debit',need)
        return row
    def close(self):self.db.close()

def trial(room,backup,migration,withhold=False,shrink=False,method="compose"):
    r=Radio()
    with TemporaryDirectory() as td:
        main=Owner(Path(td)/"alpha","alpha",4,5)
        reserve=Owner(Path(td)/"beta","beta",1,1)
        try:
            main.add("0","credit",4)
            if not room: main.add("0.0625","credit",1)
            z=main.attempt("0.125","A","B",b"o2",r,True)
            assert z[:3]==(1,0,None)
            if room: main.add("0.1875","credit",1)
            z=main.attempt("0.25","A","B",b"OLD",r)
            assert z[:3]==(1,1,b"OLD")
            assert r.send("1.5","Side","Far",b"G")[2]==b"G"
            old={o.identity:o.export() for o in (main,reserve)}
            if shrink:main.add("1.625","cap",0)
            # Receipt from another bank exporting a same-valued source is
            # not allowed to spend the retired sender's physical reserve.
            # A recognized operator replacement does not clear a bank.
            old_trace=tuple(r.tape)
            if migration: main.restart()
            q,cap=main.read()
            record=summary(main.word())
            assert record.at(4)==q==int(room and not shrink)
            allowed_banks=("alpha",) if backup=="refused" else ("alpha","beta") if backup=="independent" else ("alpha","alpha")
            slots=[('A',main),('Private',reserve if allowed_banks[1:]==('beta',) else main)]
            if backup=="refused":slots=slots[:1]
            if withhold:slots=[]
            selected=next(((addr,bank) for addr,bank in slots if bank.current(old[bank.identity],method)>=1),None)
            if selected:
                addr,bank=selected
                assert (row:=bank.attempt("2","A" if addr=="A" else "Private","B",b"S",r))==(1,1,b"S",1,1)
                used=bank.identity
            else:used=None
            expected="alpha" if room and not shrink else "beta" if backup=="independent" else None
            assert used==(None if withhold else expected)
            assert main.read()[0]==q-int(used=="alpha") and reserve.read()[0]==1-int(used=="beta")
            assert stepwise(main.word(),4)==main.read()[0]
            return old_trace,used
        finally:
            main.close();reserve.close();r.close()

def main():
    seen=set();n=0
    for room,backup,migrate in product((0,1),("refused","alias","independent"),(0,1)):
        old,bank=trial(room,backup,migrate)
        assert (old,bank)==trial(room,backup,migrate,method="direct")
        seen.add(old)
        print(room,backup,migrate,bank or "owed")
        n+=2
    assert len(seen)==1
    for s in (False,True):
        assert trial(True,"independent",True,withhold=True,shrink=s)[1] is None
        assert trial(True,"alias",True,shrink=s)[1]==(None if s else "alpha")
        assert trial(True,"independent",True,withhold=True,shrink=s,method="direct")[1] is None
        assert trial(True,"alias",True,shrink=s,method="direct")[1]==(None if s else "alpha")
        n+=4
    print(n,"native histories; identical old transport tape, independent diagnostic retained")
if __name__=="__main__":main()
