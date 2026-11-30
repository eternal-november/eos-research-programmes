
import sqlite3

def sink(path,op,who,*v):
    args=tuple(v)+(0,)*(3-len(v))
    p=run([sys.executable,"-B",str(R/"apply_work.py"),str(path),op,who,*map(str,args)],
          capture_output=True,text=True)
    if p.returncode in (73,74):assert not p.stdout and not p.stderr;return p.returncode
    assert p.returncode==0,p.stderr
    return json.loads(p.stdout)

def effect(path,reception,hold,deadline,crash):
    assert sink(path,"arrived","receiver/Far",reception,hold,deadline)=="retained"
    who="authorized/S-handler"
    assert sink(path,crash,who)==(73 if crash=="before" else 74)
    assert sink(path,"clock","local/application-clock",reception+1)=="advanced"
    actual=reception+(crash=="before")
    result=sink(path,"normal",who)
    with closing(sqlite3.connect(path.as_uri()+'?mode=ro',uri=True)) as d:
        fx=d.execute("select occ,data,cut from effects").fetchall()
        assert d.execute("select count(*) from intake").fetchone()==(1,)
    if actual>min(hold,deadline):
        assert result=="owed" and fx==[]
        return 0
    assert result==["written" if crash=="before" else "read","work",actual]
    assert sink(path,"clock","local/application-clock",reception+2)=="advanced"
    assert sink(path,"normal",who)==["read","work",actual] # no fresh act, even after revocation
    assert fx==[("new/work","work",actual)]
    return actual

def predicted(w,bound):
    paid=w.old!="pending-loss"
    if not paid or w.lost:return paid,0
    debt=w.shared+int(w.old=="pending-ok")
    accept=min(w.expiry,w.due)-bound
    return True,min((cut for cut in (2,3) if cut<=accept and
                     4+(debt if cut==2 else 0)<=w.cap),default=0)

def main():
    count={("before",0):0,("before",1):0,("after",0):0,("after",1):0}
    with TemporaryDirectory() as t:
        root=Path(t)
        for i,case in enumerate(product(("history","pending-ok","pending-loss"),(2,3),(0,1),(0,1),(4,5),(2,3))):
            w=Config(*case)
            for bound,crash in ((0,"after"),(1,"after"),(1,"before")):
                q=root/f"{i}-{bound}-{crash}";q.mkdir()
                paid,got,applied,I=trial(q,w,bound,crash)
                assert I and (paid,got)==predicted(w,bound)
                assert applied==(got+(crash=="before") if got else 0)
                count[crash,bound]+=bool(applied)
        assert count=={("after",0):20,("after",1):4,("before",1):4,("before",0):0},count
        for i,w in enumerate((Config("history",2,0,0,4,2),
                              Config("pending-ok",3,1,0,4,3))):
            q=root/f"outside-{i}";q.mkdir()
            paid,got,applied,I=trial(q,w,0,"before")
            assert paid and I and got==w.due and not applied
    print("Fixed source: 20 delivery-plus-application profiles when commit survives a lost reply.")
    print("If the admitted crash may occur before commit, one reserved cut reduces the robust full-floor set to four profiles.")
    print("Two unreserved deadline controls deliver a packet but cannot complete a new write on time.")
    print("Historical repeats return the actual commit cut without repeating an effect; independent service persists.")
if __name__=="__main__":main()
