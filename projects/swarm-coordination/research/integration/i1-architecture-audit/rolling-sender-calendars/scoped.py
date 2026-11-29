from solver import calendar,assign
from subprocess import run
import sqlite3
import sys

WORLD={"A":(9,19),"B":(10,10)}

def live(wire,cap,jobs,planned):
    with sqlite3.connect(":memory:") as c:
        c.executescript("""CREATE TABLE rights(k TEXT PRIMARY KEY,lo INT,hi INT);
           CREATE TABLE paid(k TEXT PRIMARY KEY);""")
        c.executemany("INSERT INTO rights VALUES(?,?,?)",[(k,*d) for k,d in jobs.items()])
        sends=[(0,"D"),*planned]
        data=f"{cap} {len(sends)} "+" ".join(f"{t} {k}" for t,k in sends)+"\n"
        p=run([wire],input=data,text=True,capture_output=True,check=True)
        observed=[(int(t),v) for t,v in (s.split(":") for s in p.stdout.split())]
        assert len(observed)==len(set(observed)) and set(observed)<=set(sends)
        rt="".join(v for t,v in observed)
        assert rt.startswith("D") and rt.count("D")==1
        for t,k in observed:
            if k!="D":c.execute("INSERT OR IGNORE INTO paid SELECT k FROM rights WHERE k=? AND lo<=? AND hi>=?",(k,t,t))
        return rt,c.execute("SELECT COUNT(*) FROM paid").fetchone()[0]

def main(wire):
    for desc,cap,jobs,want in (
      ("current windows",1,WORLD,True),
      ("one tick narrower",1,{"A":(9,18),"B":(10,10)},False),
      ("extra native byte",2,{"A":(9,18),"B":(10,10)},True)):
        # The solver sees qualified published intervals, not trial effects.
        names=tuple(jobs);relative=tuple((a-9,b-9) for a,b in jobs.values());x=calendar(relative,(-9,),8,cap)
        assert (x is not None)==want
        if not want:
            assert live(wire,1,jobs,[(10,"B"),(18,"A")])==("DB",1)
            print(desc,"no full schedule; an 8-tick-old B debit still blocks A; old delivered")
            continue
        out=[(t+9,names[j]) for t,j in assign(relative,x)]
        assert live(wire,cap,jobs,out)[1]==2
        print(desc,"selected times",out,"both qualified effects; old delivered")
    assert live(wire,1,WORLD,[(9,"A"),(10,"B")])==("DA",1)
    print("earliest-send EDF legal prefix settles only flexible A; urgent B misses; old delivered")
if __name__=="__main__":main(sys.argv[1])
