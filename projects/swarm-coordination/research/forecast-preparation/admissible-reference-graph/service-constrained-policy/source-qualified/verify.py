from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
from authority import setup, connect, attempt

ROOT=Path(__file__).resolve().parent
NATIVE=Path(sys.argv[1]).resolve()

def pick(plan,current):
    endpoint,same_tx,same_rx,ready=plan
    actor,mount,generation,live=current
    ok=(actor=="Observer" and mount==endpoint and live==1 and generation==0)
    return actor if ok and same_tx and same_rx and ready else "none"

def run(g,x,mandatory,drift,rival,scope,revoke,policy,stage):
    cap=5 if policy=="thick" else 4
    owners=["P","Q"]
    with tempfile.TemporaryDirectory() as p:
      path=Path(p)/"owner.db"
      setup(path,owners[g],scope)
      db=connect(path)
      p=subprocess.Popen([str(NATIVE),*[str(i) for i in (x,cap,drift,rival,stage)]],
          stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
      def read(): return p.stdout.readline().split()
      def write(v): print(v,file=p.stdin,flush=True)
      eid,tx,rx,ok=read()
      plan=(eid,int(tx),int(rx),int(ok))
      if revoke:
        subprocess.run([sys.executable,str(ROOT/"authority.py"),str(path),"revoke"],check=True)
      def step(name):
        write(name)
        return tuple(map(int,read()))
      selectors={
        "portable": pick,
        "unchecked": lambda _p,_c:"Observer",
        "fixed": lambda _p,_c:"P",
        "thick": lambda _p,_c:"P",
        "none": lambda _p,_c:"none",
      }
      who,debit,result,load=attempt(db,plan,selectors[policy],step)
      audit=db.execute("SELECT actor,generation,debit,result FROM effects").fetchall()
      assert len(audit)==int(who!="none")
      if audit: assert audit[0][0]==who and audit[0][2:]==(debit,result)
      if mandatory:
        subprocess.run([sys.executable,str(ROOT/"authority.py"),str(path),"rebind"],check=True)
      # Real independently published later owner determines the protected send.
      owner,gen=db.execute("SELECT owner,generation FROM old WHERE id=1").fetchone()
      assert (owner,gen)==(owners[g^mandatory],mandatory)
      write(owner)
      old,side,deploy,receipt,p_bytes,q_bytes,a_bytes=read()
      assert p.wait(timeout=4)==0
      db.close()
      return (who,debit,result,load,int(old),int(side),int(deploy),receipt,int(p_bytes),int(q_bytes),int(a_bytes))

def ref(g,x,mandatory,drift,rival,scope,revoke,policy,stage):
    # Same-information ordinary predicate. Shared phase geometry included
    # independently for scoring actual native observations after dispatch.
    cap=5 if policy=="thick" else 4
    if policy=="portable":
        name="Observer" if drift==0 and not rival and scope and not revoke else "none"
    else: name={"unchecked":"Observer","thick":"P","fixed":"P","none":"none"}[policy]
    old_sender=["P","Q"][g^mandatory]
    used={n:0 for n in ["P","Q","Observer","none"]}
    used["Observer"]=4*rival
    attempted=name!="none" and used[name]<cap
    used[name]+=int(attempted)
    inversion=(drift in (2,3)) ^ (drift==1 and name=="Observer")
    measured=int(attempted and (x^inversion))
    old=int(used[old_sender]+4<=cap)
    used[old_sender]+=old*4
    return (name,int(attempted),measured,rival,old,1,int(stage==x),old_sender if old else "none",
            used["P"],used["Q"],used["Observer"])

def main():
    audited=0
    table={}
    # Keep positive cross product and material scoped adverse cases; the
    # remaining bits can be recombined with the same explicit replay interface.
    for g,x,m in product(range(2),repeat=3):
      for d,r,s,v in [(0,0,1,0),(0,1,1,0),(0,0,0,0),(0,0,1,1),
                      (1,0,1,0),(2,0,1,0),(3,0,1,0),(1,1,1,0)]:
        for pol in ("portable","unchecked","fixed","thick","none"):
          args=g,x,m,d,r,s,v,pol,x
          direct=ref(*args)
          actual=run(*args)
          assert direct==actual,(args,direct,actual)
          audited+=1
          table[args[:-1]]=actual
    for g,x,m in product(range(2),repeat=3):
        good=table[g,x,m,0,0,1,0,"portable"]
        assert good[:7]==("Observer",1,x,0,1,1,1)
        assert table[g,x,m,1,0,1,0,"unchecked"][2]==1-x
        assert table[g,x,m,2,0,1,0,"unchecked"][2]==1-x
        assert table[g,x,m,3,0,1,0,"unchecked"][2]==1-x
        assert table[g,x,m,0,1,1,0,"unchecked"][1]==0
        assert table[g,x,m,0,0,1,0,"fixed"][4]==int((g^m)!=0)
        assert table[g,x,m,0,0,1,0,"thick"][4]==1
        for d,r,s,v in ((1,0,1,0),(2,0,1,0),(3,0,1,0),(0,1,1,0),(0,0,0,0),(0,0,1,1)):
           assert table[g,x,m,d,r,s,v,"portable"][:2]==("none",0)
           assert table[g,x,m,d,r,s,v,"portable"][4:6]==(1,1)
    ## Two known public strata as in the #1183 dependent pilot. Route phase
    ## can change only in the previously hidden mandatory-rebind stratum.
    sigs=[]
    for theta in (0,1):
        sigs.append(Counter())
        labs=0
        for m,g in product(range(2),repeat=2):
            x=theta*m; weight=3 if m else 1
            a=table[g,x,m,0,0,1,0,"portable"]
            assert a[1]==1
            sigs[-1][m,g,a[2]]+=weight
            labs+=weight*a[2]
        assert F(labs,8)==theta*F(3,4)
    assert sigs[0]!=sigs[1]
    print(f"{audited} exact paired native/ordinary-direct paths; all separate diagnostic duties complete")
    print("separate granted observer restores the omitted stratum at cap 4; cap-5 fixed sender ties on service")
    print("mirrored sender/receiver and endpoint rebind reverse the unqualified label; guard declines sample")
    print("busy sender, missing permit and intervening revocation decline without new debit")
    print("previously non-identifiable population pair separates: p=0 vs 3/4")

if __name__=="__main__":
    main()
