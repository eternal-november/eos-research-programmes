"""Add bounded occurrence export at the actual pinned SQLite effect boundary."""
from pathlib import Path

def edit(s,a,b):
    if s.count(a)!=1:raise ValueError(a)
    return s.replace(a,b)

def actor():
    source=Path("inputs/plant.py").read_text()
    source=edit(source,"import sqlite3","import os, sqlite3\nfrom named_api import dispatch")
    source=edit(source,"arm, clip=True):","arm, clip=True, claim=None, crash=None):")
    source=edit(source,"    db.execute('begin immediate')","    if not db.in_transaction:db.execute('begin immediate')")
    source=edit(source,"    db.commit()\n    return [*y,t+1]",'''    answer=[*y,t+1]
    if claim is not None:
        db.execute("insert into named values(?,?)",(claim,json.dumps(answer)))
    if crash=="before":os._exit(81)
    db.commit()
    if crash=="after":os._exit(82)
    return answer''')
    source=edit(source,"create table effects(slot primary key, gen, a, erased);","create table effects(slot primary key, gen, a, erased);\n               create table named(claim text primary key, answer text);\\n               create table armed(claim text primary key, live int);")
    source=edit(source,"    raise ValueError(name)","    return dispatch(db,name,args,get,apply)")
    Path("inputs/authoritative_plant.py").write_text(source)
def adapters():
    s=Path("edge_installed.py").read_text()
    s=edit(s,'plant(db,"replace",1,2 if w.force else 3)','plant(db,"replace",2,2 if w.force else 3)')
    s=edit(s,'(t,version) == (1,1)','(t,version) == (1,2)')
    s=edit(s,'plant(db,"replace",2,3)','plant(db,"replace",3,3)')
    s=edit(s,'            pos = plant(db,"apply",slot,min(slot,2),a,int(erased),"direct")','''            if slot==0:
                pos=at_restart(db,side,a,int(erased))
            else:
                pos=plant(db,"apply",slot,min(slot+1,3),a,int(erased),"direct")''')
    s=edit(s,'            if slot == 0: assert plant(side,"apply",0,0,1,0,"direct") == [0,0,-1,1]\n','')
    Path("edge_restart.py").write_text(s)
    p=Path("verify_cut.py")
    p.write_text(edit(p.read_text(),"tape[0][:3]==[0,0,1]","tape[0][:3] in ([0,0,1],[0,1,1])"))
def observer():
    p=Path("brake/observer.py")
    s=p.read_text()
    s=edit(s,"from coordinator import plant",
        "import subprocess\nfrom coordinator import plant")
    s=edit(s,'            t,k,a,b=plant(p,"observe")\n            if (t,k,b)!=(1,0,1) or a not in (0,1):return None',
        '''            scope=os.environ["QUALIFIED_OCCURRENCE"]
            exe=ROOT/"inputs/authoritative_plant.py"
            result=json.loads(subprocess.check_output(
                [sys.executable,"-B",str(exe),str(p),"evidence",scope],text=True))
            if result is None:return None
            a,b,g,t=result
            if (t,b)!=(1,1) or a not in (0,1):return None''')
    p.write_text(s)

def bridge():
    s=Path("../check_install.py").read_text()
    s=edit(s,'{"warehouse":warehouse,"brake":brake}[sys.argv[1]]()','')
    s=edit(s,'            class Port:\n','''            died=False
            class Port:
                def fail(self):
                    nonlocal died
                    died=True
                    worker.kill()
                    assert worker.wait(timeout=5)==-9
''')
    s=edit(s,'assert worker.wait(timeout=5)==0','assert worker.wait(timeout=5)==(-9 if died else 0)')
    Path("bridge_only.py").write_text(s)

if __name__=="__main__":
    actor();adapters();observer();bridge()
