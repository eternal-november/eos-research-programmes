"""Joined authored actuator transcript and pinned native callback evidence."""
from collections import defaultdict,Counter
from itertools import product
from fractions import Fraction as F
from pathlib import Path
import sqlite3
import sys
from exact_work_windows import execute

def source_rows(raw):
    ledger=sqlite3.connect(':memory:')
    ledger.executescript("""
        CREATE TABLE run(key INTEGER PRIMARY KEY, cue INTEGER, old_ok INTEGER,
          marker_at_booking INTEGER, marker_ever INTEGER);
        CREATE TABLE launch(key INTEGER PRIMARY KEY, first_slot INTEGER NOT NULL);
    """)
    judge={}
    for key,line in enumerate(Path(raw).read_text().splitlines()):
        kind,c,early,seen,arrived,tag,t,u,i,oldok,r,*_ = line.split()
        assert (kind,tag)==('MARKER','ROW')
        c,early,seen,arrived,t,u,i,oldok,r=map(int,(c,early,seen,arrived,t,u,i,oldok,r))
        assert bool(oldok)==(u!=0)
        # Local owner emits the first actual service slot of precisely the
        # already owed window task. No optional job is ever inserted.
        work=(('pre-existing check',0,5,3),('late-authority task',r,19,3),
              ('withdrawal',0,20,13),('unrelated follow-through',0,24,2))
        events,pending=execute(work,(1<<24)-1,24)
        assert not pending and all(j!='new request' for _,j in events)
        first=min(s for s,j in events if j=='late-authority task')
        assert first==r
        with ledger:
            ledger.execute('INSERT INTO run VALUES(?,?,?,?,?)',(key,i,oldok,seen,arrived))
            ledger.execute('INSERT INTO launch VALUES(?,?)',(key,first))
        judge[key]=c,t,early,u
    assert len(judge)==64
    records=ledger.execute('SELECT run.*, first_slot FROM run JOIN launch USING(key)').fetchall()
    for key,i,oldok,seen,arrived,slot in records:
        yield judge[key],(i,oldok,seen,arrived,slot)

def classify(old_ok,marker,slot,qualified):
    if not qualified or not old_ok or slot!=16:
        return None
    return 1 if marker else 2

def audit(raw):
    laws=defaultdict(list)
    for (c,t,e,u),v in source_rows(raw):
        laws[c,t,e].append(v)
    for t,e in product((0,1),repeat=2):
        d,s=laws[1,t,e],laws[2,t,e]
        assert len(d)==len(s)==8
        assert Counter(x[:4] for x in d)==Counter(x[:4] for x in s)
        assert Counter((x[0],x[1],x[4]) for x in d)==Counter((x[0],x[1],x[4]) for x in s)
        # Early at-booking receipt and eventual receipt agree; the late
        # nonfailure and danger records share the same at-booking view.
        p={c:sum(classify(x[1],x[3],x[4],True)==c for x in laws[c,t,e])/F(8)
           for c in (1,2)}
        assert p=={1:F(1,8),2:F(1,8)}
        for c in (1,2):
            assert all(classify(x[1],x[3],x[4],True) in (None,c) for x in laws[c,t,e])
            assert all(classify(x[1],x[3],x[4],False) is None for x in laws[c,t,e])
        if not e:
            assert any(classify(x[1],x[2],x[4],True)==2 for x in d)
        # A naive join can move the marker from the surviving late atom
        # to another surviving atom at the same qualified basic cue,
        # leaving every one-port marginal unchanged.
        fake=list(d)
        a=next(j for j,x in enumerate(fake) if x[1] and x[3] and x[4]==16)
        b=next(j for j,x in enumerate(fake) if x[0]==fake[a][0] and x[1] and not x[3] and x[4]==15)
        A,B=fake[a],fake[b]
        fake[a]=(*A[:2],B[2],B[3],A[4])
        fake[b]=(*B[:2],A[2],A[3],B[4])
        assert Counter(x[:4] for x in fake)==Counter(x[:4] for x in d)
        assert Counter((x[0],x[1],x[4]) for x in fake)==Counter((x[0],x[1],x[4]) for x in d)
        assert sum(classify(x[1],x[3],x[4],True)==2 for x in fake)==1
    print('source laws and timing arms',len(laws),'raw matched episodes',sum(map(len,laws.values())))
    for n in (1,8,16,22,23):
        print('no certificate after',n,'attempts',float(F(7,8)**n))
    assert F(7,8)**22>F(1,20)>=F(7,8)**23
    p=e=F(1,8); alpha=F(1,2)
    choices=(F(0),p*e,min(p,e))
    ans=tuple(F(1,4)+alpha*p+(1-alpha)*z for z in choices)
    assert ans==(F(5,16),F(41,128),F(3,8))
    print('same error rate disjoint, independent, coincident:',*ans)
if __name__=='__main__':
    audit(sys.argv[1])
