from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from authority import setup, connect

root=Path(__file__).resolve().parent
exe=Path(sys.argv[1]).resolve()

def source(path, kind):
  d=connect(path)
  d.execute("BEGIN IMMEDIATE")
  spent,seen,qualified=d.execute("SELECT debit,delivered,qualified FROM step1 WHERE id=1").fetchone()
  allow=spent==1 and qualified and (kind=="result" or seen)
  d.execute("INSERT INTO stage2 VALUES(1,?,?,0)",("B",int(allow)))
  d.commit()
  d.close()

def run(x,y,q,m,g,kind,stage,revoked=False):
  with TemporaryDirectory() as tmp:
    path=Path(tmp)/"source.db";setup(path,["P","Q"][g],1)
    db=connect(path)
    db.executescript("""
      CREATE TABLE step1(id PRIMARY KEY, debit, delivered, qualified);
      CREATE TABLE stage2(id PRIMARY KEY, owner, live, generation);
      CREATE TABLE step2(id PRIMARY KEY, owner, generation, debit, delivered);
    """)
    io=sp.Popen([str(exe),*[str(i) for i in (x,y,q,stage)]],text=True,stdin=sp.PIPE,stdout=sp.PIPE)
    def read(): return tuple(map(int,io.stdout.readline().split()))
    def send(word): print(word,file=io.stdin,flush=True)
    charge,presence,scope,older=read()
    db.execute("INSERT INTO step1 VALUES(1,?,?,?)",(charge,presence,scope))
    sp.run([sys.executable,__file__,"source",str(path),kind],check=True)
    if revoked: db.execute("UPDATE stage2 SET live=0,generation=1 WHERE id=1")
    db.execute("BEGIN IMMEDIATE")
    owner,live,epoch=db.execute("SELECT owner,live,generation FROM stage2 WHERE id=1").fetchone()
    name="A" if kind=="blind-first" else ("B" if owner=="B" and live and epoch==0 else "none")
    send(name)
    second=read()
    assert len(second)==2
    if name!="none": db.execute("INSERT INTO step2 VALUES(1,?,?,?,?)",(name,epoch,*second))
    db.commit()
    if m: sp.run([sys.executable,str(root/"authority.py"),str(path),"rebind"],check=True)
    future=db.execute("SELECT owner,generation FROM old WHERE id=1").fetchone()
    assert future==(["P","Q"][g^m],m)
    send(future[0])
    end=read()
    assert second==end[:2]
    assert io.wait(timeout=4)==0
    db.close()
  return (charge,presence,scope,older,name,*end)

def ref(x,y,q,m,g,kind,stage,revoked):
   name="A" if kind=="blind-first" else ("B" if q and not revoked and (kind=="result" or x) else "none")
   after=int(name=="B")
   return (1,x*q,q,1,name,after,y*after,1,1,int(stage==(x^y)),4,after)

def main():
  rows={}
  for x,y,q,m,g,k,r,stage in product(range(2),range(2),range(2),range(2),range(2),
      ("callback","result","blind-first"),[False,True],range(2)):
    args=x,y,q,m,g,k,stage,r
    rows[args]=run(*args)
    assert rows[args]==ref(*args),(args,rows[args],ref(*args))
  values=[]
  for kind in ("callback","result"):
     sigs=[]
     for theta in range(2):
       sig=Counter()
       actual=0
       for x,g,m in product(range(2),repeat=3):
         mass=1 if x else 3
         y=theta*(1-x)
         trace=rows[x,y,1,m,g,kind,0,False]
         public=trace[:9]+trace[10:]
         sig[(g,m,public)]+=mass
         actual+=mass*(x^y)
       sigs.append(sig)
       if kind=="result": values.append(Fraction(actual,16))
     assert (sigs[0]==sigs[1])==(kind=="callback")
  assert values==[Fraction(1,4),Fraction(1)]
  print(f"{len(rows)} exact native/direct matches with independent later owner rebind and retained side service")
  print("the first sample spends the last A byte for both signs; the authorized second sender becomes usable after a qualifying result")
  print("a callback-only grant misses true negatives and cannot separate p=1/4 from p=1; negative-or-positive qualification separates")
  print("an unqualified silence or a revoked second writer stays unresolved; exact same-information direct policy ties")

if __name__=="__main__":
  if sys.argv[1]=="source":
    source(sys.argv[2],sys.argv[3])
  else:
    main()
