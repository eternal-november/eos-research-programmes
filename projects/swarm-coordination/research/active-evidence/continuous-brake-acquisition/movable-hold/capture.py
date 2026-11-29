"""Acquire a protected calendar bit only from a qualified simulated trace."""
from fractions import Fraction as F
from contextlib import closing
from itertools import product
from pathlib import Path
import sqlite3
from subprocess import run
import sys
from tempfile import TemporaryDirectory
from audit import direct_walk
from frontier import E,L,top
from envelope import split,construct
from movable import trace,choose

def provision(db,profile):
    with closing(sqlite3.connect(db)) as c:
        c.executescript("""
          CREATE TABLE Calendar (tick INTEGER PRIMARY KEY, rate INTEGER);
          CREATE TABLE SourceRun (t0 TEXT, t1 TEXT, rear0 TEXT, front0 TEXT,
              rearBrake TEXT, frontBrake TEXT, gap0 TEXT);
          CREATE TABLE Qualified (sigma TEXT, duration TEXT, speed TEXT, bit INTEGER);
          CREATE TRIGGER freeze_calendar BEFORE UPDATE ON Calendar BEGIN
            SELECT RAISE(ABORT,'provision is sealed'); END;
          CREATE TRIGGER freeze_removal BEFORE DELETE ON Calendar BEGIN
            SELECT RAISE(ABORT,'provision is sealed'); END;
        """)
        c.executemany("INSERT INTO Calendar values(?,?)",[(i,int(c)) for i,(_,c) in enumerate(profile)])
        c.commit()

def qualify(db,seq,start,d,V,lead,t):
    with closing(sqlite3.connect(db)) as c:
        c.execute("BEGIN IMMEDIATE")
        r=f=F(1); z=a=F(0); h=F(0); max_speed=F(0); equal=True
        for w,rate,u in seq:
            assert w>=0 and rate==1 and abs(u)<=rate
            if not w:continue
            rb,fb=(rate+u)/2,(rate-u)/2
            end=a+w
            c.execute("INSERT INTO SourceRun values(?,?,?,?,?,?,?)",
                      tuple(map(str,(a,end,r,f,rb,fb,z))))
            i,j=max(a,start),min(end,start+d)
            if j>i:
                h+=j-i
                equal=equal and rb==fb
                max_speed=max(max_speed, abs(f-r+(rb-fb)*(i-a)), abs(f-r+(rb-fb)*(j-a)))
            z+=w*(f-r)+w*w*(rb-fb)/2
            r-=w*rb; f-=w*fb
            assert min(r,f)>=0
            a=end
            if end==start+d:
                if h==d and equal and max_speed<=V and end+lead<=t:
                    bit,=c.execute("SELECT rate FROM Calendar WHERE tick=1").fetchone()
                    c.execute("INSERT INTO Qualified values(?,?,?,?)",(str(start),str(d),str(max_speed),bit))
                c.commit()
                c.execute("BEGIN IMMEDIATE")
        assert a==t
        c.commit()
    with closing(sqlite3.connect(db)) as c:
        return c.execute("SELECT bit FROM Qualified").fetchone()

def send(wire,row,available):
    data="2 1 0 1 P D\n" if row is None else f"2 2 0 1 P D 4 {int(available)} Q {row[0]}\n"
    obs=run([wire],input=data,capture_output=True,text=True,check=True).stdout.split()
    if row is None:
        assert obs==["P:D"]
        return None
    assert obs==["P:D",f"Q:{row[0]}" if available else "-"]
    return int(obs[1].split(":")[1]) if available else None

D,T,Y=F(1,10),F(1,2),F(37,40)
# planned V, planned latest start, supplier V, protocol lead, channel, target
CASES=[
 ("fixed-early",0,F(2,5),2,0,True,False),
 ("movable",2,F(2,5),2,0,True,True),
 ("zero-relative-adapted",0,F(2,5),0,0,True,False),
 ("zero-relative-unadapted",2,F(2,5),0,0,True,False),
 ("speed-edge",F(9,40),F(2,5),F(9,40),0,True,True),
 ("speed-below",F(11,50),F(2,5),F(11,50),0,True,False),
 ("lead-edge",2,F(9,40),2,F(7,40),True,True),
 ("lead-above",2,F(1,5),2,F(1,5),True,False),
 ("lead-unadapted",2,F(2,5),2,F(7,40),True,False),
 ("erased",2,F(2,5),2,0,False,False),
]

def main(wire):
    count=0
    for profile,case in product((E,L),CASES):
        label,V,a,sourceV,lead,path,wanted=case
        start,k,cap=choose(D,T,V,a)
        pre,g=trace(D,T,V,start,k)
        with TemporaryDirectory() as tmp:
            db=Path(tmp)/"source.db"
            provision(db,profile)
            qualified=qualify(db,pre,start,D,sourceV,lead,T)
            delivered=send(wire,qualified,path)
        assert (qualified is None)==label.endswith("unadapted")
        if delivered is not None:
            rec=E if delivered else L
            assert rec==profile
            _,tail=split(rec,T)
            target=min(Y,cap)
            plan=construct(tail,k,g,-2,2,target)
        else:
            # Hold the differential at zero until the real rate fork.
            # No invented negative profile bit, no obligation to certify
            # the historical forecast from eventual safe motion.
            gap=g+k*(1-T)
            target=gap+top(F(1),k)
            _,tail=split(profile,F(1))
            plan=[(1-T,F(1),F(0))]+construct(tail,k,gap,-2,2,target)
            assert target<Y
        assert direct_walk(profile,F(0),F(0),-2,2,pre+plan)==target
        assert (target==Y)==wanted
        count+=wanted
        print('calendar',''.join(str(c) for _,c in profile),label,'qualified',int(qualified is not None),
              'delivered',int(delivered is not None),'target',int(wanted),'diagnostic delivered')
    print('exact active target',count,'of 20; all 20 safe stops')
if __name__=='__main__':main(sys.argv[1])
