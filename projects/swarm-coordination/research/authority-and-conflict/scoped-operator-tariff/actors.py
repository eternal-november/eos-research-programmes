"""Two local ledgers: no common controller or real payments."""
import sqlite3,sys
from tariffs import GROUPS,windows,common,hold_up

def db(path):
    d=sqlite3.connect(path,isolation_level=None,timeout=5)
    d.execute("PRAGMA journal_mode=WAL")
    return d

def create_a(path,v,c,mode):
    a=db(path);a.executescript("""
      CREATE TABLE private (id PRIMARY KEY, value, prep, paid, regime);
      CREATE TABLE proposals(id PRIMARY KEY, epoch, fee);
    """)
    # Only the prospective tariff charter is seen by this decision.
    # Lost, blocked and stale cue controls challenge the installed scope
    # afterward; they are not modeled as known initial guarantees.
    will_prepare=(mode in ("role","direct") and all(common(windows(g)) is not None for g in GROUPS))
    if mode=="flat":will_prepare=common(windows(GROUPS[0]+GROUPS[1])) is not None
    elif mode=="spot":will_prepare=all(hold_up(*x)[1] for group in GROUPS for x in group)
    a.execute("INSERT INTO private VALUES(1,?,?,?,?)",(v,c,int(will_prepare)*c,mode))
    a.close()

def propose(path,epoch_s,tag_s,expected):
    a=db(path)
    v,c,prepared,mode=a.execute("SELECT value,prep,paid,regime FROM private").fetchone()
    if not prepared or epoch_s<0 or epoch_s!=expected or tag_s not in (0,1):
        print("-");return
    # Shareable label means a member of a declared charter class, not the
    # source's hidden cost or private receipt history.
    label=tag_s^epoch_s
    if mode=="direct":
        q=min(i for i in range(v) if all(j+1<=i<=k-s-1 for j,k,s in GROUPS[label]))
    else:q=common(windows(GROUPS[label]))
    assert q is not None and v-q-c>=1
    a.execute("INSERT INTO proposals VALUES(1,?,?)",(epoch_s,q))
    print(chr(ord("A")+q))
    a.close()

def create_owner(path,tag,cost,clear):
    p=db(path);p.executescript("""
      CREATE TABLE role(id PRIMARY KEY, holder, epoch, class);
      CREATE TABLE private(id PRIMARY KEY, reservation, clear);
      CREATE TABLE exact_old(id PRIMARY KEY, paid);
      CREATE TABLE applied(id PRIMARY KEY, actor, fee);
      CREATE TABLE next_power(id PRIMARY KEY, holder);
      INSERT INTO exact_old VALUES(1,'old-report-already-earned');
      INSERT INTO next_power VALUES(1,'C');
      CREATE TABLE bay(id PRIMARY KEY, position);
      INSERT INTO bay VALUES(1,0);
      CREATE TABLE later(id PRIMARY KEY, actor);
    """)
    p.execute("INSERT INTO role VALUES(1,'B',0,?)",(tag,))
    p.execute("INSERT INTO private VALUES(1,?,?)",(cost,clear))
    p.close()

def role_switch(path,mode):
    p=db(path);p.execute("BEGIN IMMEDIATE")
    if mode=="replace":
        p.execute("UPDATE role SET holder='C' WHERE id=1 AND holder='B'")
    else:
        p.execute("UPDATE role SET epoch=1 WHERE id=1 AND holder='C'")
    p.commit();p.close()

def apply(path,actor,observed,tag,scope):
    d=db(path);d.execute("BEGIN IMMEDIATE")
    holder,epoch,cls=d.execute("SELECT holder,epoch,class FROM role WHERE id=1").fetchone()
    cost,clear=d.execute("SELECT reservation,clear FROM private WHERE id=1").fetchone()
    fee=ord(observed)-ord("A") if observed!="-" else -1
    legal=(holder==actor and epoch==scope and (tag^epoch)==cls and observed!="-")
    eligible=legal and fee==common(windows(GROUPS[cls]))
    accept=eligible and clear and fee-cost>=1
    if accept:
        d.execute("INSERT INTO applied VALUES(1,?,?)",(actor,fee))
        assert d.execute("SELECT position FROM bay WHERE id=1").fetchone()==(0,)
        d.execute("UPDATE bay SET position=1 WHERE id=1")
        d.execute("UPDATE next_power SET holder='A' WHERE id=1")
    d.commit();d.close()

def follow(path,actor):
    d=db(path);d.execute("BEGIN IMMEDIATE")
    holder=d.execute("SELECT holder FROM next_power WHERE id=1").fetchone()[0]
    x=d.execute("SELECT position FROM bay WHERE id=1").fetchone()[0]
    if actor==holder=="A" and x==1:
        d.execute("UPDATE bay SET position=2 WHERE id=1")
        d.execute("INSERT INTO later VALUES(1,?)",(actor,))
    d.commit();d.close()

if __name__=="__main__":
    action,path,*args=sys.argv[1:]
    if action=="prep":
        create_a(path,int(args[0]),int(args[1]),args[2])
    elif action=="quote":propose(path,*map(int,args))
    elif action=="switch":role_switch(path,args[0])
    elif action=="apply":apply(path,args[0],args[1],int(args[2]),int(args[3]))
    elif action=="follow":follow(path,args[0])
    else:raise ValueError(action)
