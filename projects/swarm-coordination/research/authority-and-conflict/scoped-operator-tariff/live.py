from pathlib import Path
import subprocess as sp,sys,tempfile
from itertools import product
from actors import db,create_owner
from tariffs import GROUPS
P=Path(__file__).resolve().parent

def actor(*args,capture=False):
    x=sp.run([sys.executable,str(P/"actors.py"),*map(str,args)],check=True,
             text=True,capture_output=capture)
    return x.stdout.strip() if capture else None

def check(exe,cls,k,mode,shared,cap,lost,update,fresh,clear,old_actor):
    cost,V,prep=GROUPS[cls][k]
    with tempfile.TemporaryDirectory() as w:
      a,n=Path(w)/"claimant.db",Path(w)/"gate.db"
      create_owner(n,cls,cost,clear)
      actor("prep",a,V,prep,mode)
      actor("switch",n,"replace") # successor acts after originally prepared context
      if update and fresh:actor("switch",n,"new-epoch")
      g=db(n)
      emitter,issued,truth=g.execute("SELECT holder,epoch,class FROM role").fetchone()
      assert emitter=="C";g.close()
      p=sp.Popen([exe,*map(str,(truth^issued,issued,shared,cap,lost))],
                 stdin=sp.PIPE,stdout=sp.PIPE,text=True)
      tag,epoch,old,side,debit=map(int,p.stdout.readline().split())
      assert old==side==debit==1
      if update and not fresh:actor("switch",n,"new-epoch")
      # Epoch is the authorized local read of source identity; it supplies
      # no private cost, buyer valuation or future clearance bit.
      public=db(n);expected=public.execute("SELECT epoch FROM role WHERE id=1").fetchone()[0];public.close()
      assert expected==update
      proposal=actor("quote",a,epoch,tag,expected,capture=True)
      print(proposal,file=p.stdin,flush=True)
      got,old,side=p.stdout.readline().split()
      assert got==proposal and old==side=="1";assert p.wait(timeout=4)==0
      actor("apply",n,"B" if old_actor else "C",got,tag,epoch)
      actor("follow",n,"C")
      actor("follow",n,"A")
      d=db(n);actual=d.execute("SELECT actor,fee FROM applied").fetchall()
      delegate=d.execute("SELECT holder FROM next_power").fetchone()[0]
      assert d.execute("SELECT paid FROM exact_old").fetchone()==("old-report-already-earned",)
      later=d.execute("SELECT actor FROM later").fetchall()
      x=d.execute("SELECT position FROM bay WHERE id=1").fetchone()[0]
      d.close()
      d=db(a);sunk=d.execute("SELECT paid FROM private").fetchone()[0]
      gates=d.execute("SELECT epoch,fee FROM proposals").fetchall();d.close()
      good=not lost and (not shared or cap==5) and (not update or fresh)
      active=mode in ("role","direct")
      assert sunk==prep*active
      price=(3,8)[cls]
      assert gates==([(expected,price)] if active and good else [])
      passes=active and good and clear and not old_actor
      assert actual==([("C",price)] if passes else [])
      assert (delegate=="A")==bool(passes)
      assert x==2*passes and later==([("A",)] if passes else [])
      return sunk,gates,actual,delegate

def main():
    exe=str(Path(sys.argv[1]).resolve())
    cases=[
      (0,4,0,0,1,1,0),(1,4,0,0,1,1,0),(1,5,0,0,1,1,0),
      (0,4,1,0,1,1,0),(0,4,0,1,0,1,0),(0,4,0,1,1,1,0),
      (0,4,0,0,1,0,0),(0,4,0,0,1,1,1)
    ]
    count=0
    for c,k,case in product(range(2),range(3),cases):
        a=check(exe,c,k,"role",*case);b=check(exe,c,k,"direct",*case);assert a==b
        count+=2
    for c,k,r in product(range(2),range(3),("flat","spot")):
        assert check(exe,c,k,r,*cases[0])==(0,[],[],"C");count+=1
    print(f"{count} native-byte simulator comparisons with independent local claimant and writer")
    print("only the current scoped successor can execute; successful physical settlement changes the next local authorizer")
    print("old reports survive the paid cue, shared-cap refusal, stale epoch and an actual nonwaivable clearance veto")
    print("flat consent and post-preparation repricing yield no ex-ante preparation; equally informed contingent posting ties")
if __name__=="__main__":main()
