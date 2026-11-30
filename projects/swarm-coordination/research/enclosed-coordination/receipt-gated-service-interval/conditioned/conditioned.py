"""Conditional quotient only at a certified source cut; report always preserved."""
from itertools import product
from pathlib import Path
import sqlite3,subprocess as sp,sys,tempfile
from interval import paired,hull,debit,exhaustive,edf

J_old=((0,4,2),(1,3,1))
inc=((4,5,1),)
def support(epoch):
    return [(s,(1,1,1,1,int(s==epoch)),J_old) for s in (0,1)]

def predicate(s,mode,bit,good):
    possible=[(C,z) for tag,C,z in s if (not good) or tag==bit]
    assert possible
    if mode=="quotient":return min(debit(hull(paired(possible),5),inc).values())>=0
    return all(exhaustive(C,z+inc) for C,z in possible)

def live(exe,tag,change,fresh,shared,cap,drop,mode):
    with tempfile.TemporaryDirectory() as w:
      path=Path(w)/"effect.db"
      db=sqlite3.connect(path,isolation_level=None)
      db.executescript("""
        CREATE TABLE gate (id PRIMARY KEY, epoch);
        CREATE TABLE permit (id PRIMARY KEY, qualified, label);
        CREATE TABLE jobs (id PRIMARY KEY, rel, cutoff, owed);
        CREATE TABLE effects (slot, id, PRIMARY KEY(slot,id));
        INSERT INTO jobs VALUES ('old',0,4,2);
        INSERT INTO jobs VALUES ('survey',1,3,1);
        INSERT INTO gate VALUES(1,0);
      """)
      if change:
        sp.run([sys.executable,__file__,"update",str(path)],check=True)
      bits=sp.check_output([exe,str(tag),str(change if fresh else 0),str(shared),str(cap),str(drop)],text=True)
      observed,scope,old,side,charge=map(int,bits.split())
      assert old==side==charge==1
      visible=(not drop and (not shared or cap==5))
      assert (observed>=0)==visible
      db.execute("BEGIN IMMEDIATE")
      epoch=db.execute("SELECT epoch FROM gate WHERE id=1").fetchone()[0]
      valid=(observed>=0 and scope==epoch)
      admit=predicate(support(epoch),mode,observed,valid)
      if admit:
          db.execute("INSERT INTO permit VALUES(1,?,?)",(scope,observed))
          db.execute("INSERT INTO jobs VALUES('tail',4,5,1)")
      db.commit()
      record=db.execute("SELECT qualified,label FROM permit").fetchall()
      c,z=next((C,z) for k,C,z in support(epoch) if k==tag)
      for tick,enabled in enumerate(c):
          if not enabled:continue
          db.execute("BEGIN IMMEDIATE")
          due=db.execute("SELECT id FROM jobs WHERE owed>0 AND rel<=? AND cutoff>? "
                         "ORDER BY cutoff,id LIMIT 1",(tick,tick)).fetchone()
          if due:
              db.execute("UPDATE jobs SET owed=owed-1 WHERE id=?",due)
              db.execute("INSERT INTO effects VALUES(?,?)",(tick,due[0]))
          db.commit()
      assert db.execute("SELECT COUNT(*) FROM jobs WHERE owed>0").fetchone()==(0,)
      assert db.execute("SELECT slot FROM effects WHERE id='tail'").fetchall()==([(4,)] if admit else [])
      db.close()
    assert not admit or record==[(epoch,tag)]
    assert edf(c,z+(inc if admit else ()))[0]
    return admit,valid

def main():
    s0=support(0);s1=support(1)
    r=lambda s:hull(paired([(c,z) for _,c,z in s]),5)
    assert r(s0)==r(s1)
    assert predicate(s0,"quotient",0,True) and not predicate(s1,"quotient",0,True)
    cnt=0
    for tag,change,fresh,shared,cap,drop in product(range(2),range(2),range(2),range(2),(4,5),range(2)):
      a=(sys.argv[1],tag,change,fresh,shared,cap,drop)
      u=live(*a,"quotient");v=live(*a,"direct")
      assert u==v
      qualified=(not drop and (not shared or cap==5) and (fresh or not change))
      assert u==(qualified and tag==change,qualified)
      cnt+=2
    print(f"{cnt} native qualified-notice/ordinary-direct controls")
    print("same unconditional interval quotient, opposite cut-conditioned optional admission")
    print("full original report preserved; missing or stale one-byte cue falls back to exact unconditional envelope")

if __name__=="__main__":
    if sys.argv[1]=="update":
      d=sqlite3.connect(sys.argv[2],isolation_level=None)
      d.execute("UPDATE gate SET epoch=1 WHERE id=1");d.close()
    else:main()
