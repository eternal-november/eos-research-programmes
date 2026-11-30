"""One causal live job processor; source scopes and native receipts stay separate."""
from pathlib import Path
import sqlite3,subprocess,sys,tempfile
from itertools import product
from interval import paired,hull,windows,debit,edf,exhaustive

def source(regime):
    return [((int(hour==0),int(hour==1),1,1,1),((0,4,2),(r,2,1)))
            for r in (0,1) for hour in ((r^regime),)]

def independent(support):
    result={}
    for i,j in windows(5):
        result[i,j]=min(sum(c[i:j]) for c,_ in support)-max(
            sum(w for r,d,w in z if i<=r and d<=j) for _,z in support)
    return result

def connection(p):
    d=sqlite3.connect(p,isolation_level=None,timeout=4)
    d.execute("PRAGMA journal_mode=WAL")
    return d

def rebind(p):
    d=connection(p)
    d.execute("UPDATE regime SET owner=1, epoch=epoch+1 WHERE id=1")
    d.close()

def issue(d,epoch,window,kind):
    d.execute("BEGIN IMMEDIATE")
    scope,current=d.execute("SELECT owner,epoch FROM regime WHERE id=1").fetchone()
    support=source(scope)
    if kind=="envelope":
        R=hull(paired(support),5)
        accept=epoch==current and bool(min(debit(R,(window,)).values())>=0)
    else:
        accept=epoch==current and all(exhaustive(c,z+(window,)) for c,z in support)
    if accept:
        d.execute("INSERT INTO jobs VALUES('tail',4,5,1)")
    d.commit()
    return accept,scope

def live(exe,choice,mode,change,qualified,kind):
    # mode 1 and 2 actually lose the source callback, outside the positive
    # window law; the supervisor must retain the original job as owed.
    with tempfile.TemporaryDirectory() as box:
      loc=Path(box)/"work.db"
      d=connection(loc)
      d.executescript("""
        CREATE TABLE regime(id PRIMARY KEY, owner, epoch);
        CREATE TABLE jobs(id PRIMARY KEY, rel, cutoff, owed);
        CREATE TABLE effects(t, id, PRIMARY KEY(t,id));
        INSERT INTO regime VALUES(1,0,0);
        INSERT INTO jobs VALUES('old-motion',0,4,2);
        INSERT INTO jobs VALUES('survey',NULL,2,1);
      """)
      if change:subprocess.run([sys.executable,__file__,"rebind",str(loc)],check=True)
      committed,scope=issue(d,change if qualified else 0,(4,5,1),kind)
      c,z=source(scope)[choice]
      p=subprocess.Popen([exe,str(choice),str(mode)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
      seen=None
      for t,power in enumerate(c):
        clock,released,side,prior,used=map(int,p.stdout.readline().split())
        assert side==1 and clock==t
        if released:
            assert seen is None and mode==0 and used==1
            seen=t
        if mode==2 and t==choice:assert prior==1 and used==4 and not released
        if mode==1 and t==choice:assert used==1 and not released
        d.execute("BEGIN IMMEDIATE")
        if released:d.execute("UPDATE jobs SET rel=? WHERE id='survey' AND rel IS NULL",(t,))
        # An expired job is not an available opportunity, but its unserved
        # debt remains durable. Only the currently enabled slot is visible.
        if power:
            candidate=d.execute("""SELECT id FROM jobs WHERE owed>0 AND rel<=? AND cutoff>?
                                  ORDER BY cutoff,id LIMIT 1""",(t,t)).fetchone()
            if candidate:
                d.execute("UPDATE jobs SET owed=owed-1 WHERE id=?",candidate)
                d.execute("INSERT INTO effects VALUES(?,?)",(t,candidate[0]))
        d.commit()
        print(t,file=p.stdin,flush=True)
      assert p.wait(timeout=4)==0
      work=d.execute("SELECT id,owed FROM jobs ORDER BY id").fetchall()
      effects=d.execute("SELECT t,id FROM effects ORDER BY t").fetchall()
      d.close()
    if seen is None:
        # No native release -> keep owed and verify unaffected old work.
        assert ("survey",1) in work and ("old-motion",0) in work
    else:
        want=edf(c,z+(((4,5,1),) if committed else ()))[0]
        assert (not any(w for k,w in work))==want
    return committed,scope,work,effects

def main():
    a=source(0);b=source(1)
    assert sorted(c for c,j in a)==sorted(c for c,j in b)
    assert sorted(j for c,j in a)==sorted(j for c,j in b)
    assert paired(a)[1,2]==0 and paired(b)[1,2]==-1
    for scope in (0,1): assert independent(source(scope))[1,2]==-1
    checked=0
    for choice,mode,change,new in product(range(2),range(3),range(2),range(2)):
        args=(sys.argv[1],choice,mode,change,new)
        one=live(*args,"envelope");two=live(*args,"ordinary")
        assert one==two,(args,one,two)
        issued,scope,work,effects=one
        assert issued==(not change) and scope==change
        assert ("old-motion",0) in work
        if issued: assert ("tail",0) in work
        assert ("survey", int(mode!=0 or change and choice==1)) in work
        checked+=2
    print(f"{checked} matched native-release and live-source causal processing runs")
    print("identical release/capacity marginals can hide opposite legal service; complete paired scope admits precisely the feasible support")
    print("erasure or prior sender debit leaves survey explicitly owed; old motion and independent native diagnostic finish")
if __name__=="__main__":
    if sys.argv[1]=="rebind":rebind(sys.argv[2])
    else:main()
