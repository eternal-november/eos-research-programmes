"""Locally retained physical sample bindings for two successive duty owners."""
from pathlib import Path
from subprocess import check_output
import json,sqlite3,sys
from tempfile import TemporaryDirectory
from itertools import product
from phase import fold,answer,plain
from radio_io import Radio

HERE=Path(__file__).resolve().parent
WORDS={0:((-1,1),),1:((1,-1),)}
PROFILE={i:fold(w) for i,w in WORDS.items()}

def samples(source):
    return tuple((int(t),float(pos),int(b)) for t,pos,b in (
           row.split() for row in check_output([HERE/"marker",str(source)],text=True).splitlines()))

def borrowed_schedule(p,campaign,leg):
    """A separate process reads only its own accepted frozen frame."""
    with sqlite3.connect(p) as c:
        row=c.execute("select epoch, cut, mode from sample").fetchone()
        assert row[:2]==(campaign,leg)
        return WORDS[row[2]][0]

def post(path,epoch,stamp,mode):
    with sqlite3.connect(path) as c:
        c.executescript("create table if not exists sample(epoch integer, cut integer, mode integer);delete from sample;")
        c.execute("insert into sample values (?,?,?)",(epoch,stamp,mode))

def compile_report(a,b,pairs,cap,reserve,direct):
    # The certifier consumes the relation, not which actual row happened.
    assert a in (64,1024) and b in (64,1024)
    r=pairs[(a,b)]
    return plain(WORDS,WORDS,r,cap,reserve) if direct else answer(PROFILE,PROFILE,r,cap,reserve)

def suffix_report(pair,source_relation,cap,initial,actual,direct):
    left=source_relation[pair]
    reachable=tuple({v for u,v in left if plain(WORDS,{0:((),)},((u,0),),cap,initial)==actual})
    assert reachable
    trivial={0:fold(((),))}
    pairs=tuple((0,v) for v in reachable)
    return plain({0:((),)},WORDS,pairs,cap,actual) if direct else answer(trivial,PROFILE,pairs,cap,actual)

def amendment(path,old_live):
    # An independent modeled owner changes what binding can still be used.
    check_output([sys.executable,"-B",str(HERE/"joined.py"),"amend",str(path),str(int(old_live))],text=True)
    with sqlite3.connect(path) as c:return c.execute("select old_live,new_cut from scope").fetchone()

def offered():
    t=tuple(map(float,check_output([HERE/"plant","recuperate"],text=True).split()))
    assert t[0]==0 and t[2:]==(1,1,2)
    return int(t[3])

def do(path,leg,stamp,cap,q,rf,fixed_cut):
    schedule=json.loads(check_output([sys.executable,"-B",str(HERE/"joined.py"),str(path),
                                  str(19),str(stamp)],text=True))
    trace=[]
    for j,d in enumerate(schedule):
        if q+d<0:return False,q,trace
        if d>0:
            assert offered()==d
        else:
            channel="AB"[leg]
            bit=b"X" if leg==0 else b"Y"
            r=rf.send(str((fixed_cut+j)/8),channel,"J",bit,leg==0)
            assert r[:3]==((1,0,None) if leg==0 else (1,1,bit))
        q=min(cap,q+d);trace.append(q)
    return True,q,trace

def exercise(rows,kind,cap,source,direct=False):
    source_map={t:mode for t,_,mode in rows[source]}
    relation={}
    for a,b in product((64,1024),repeat=2):
        relation[(a,b)]={(dict((t,m) for t,p,m in row)[a],dict((t,m) for t,p,m in row)[b])
                           for row in rows}
    with TemporaryDirectory() as d:
        a,b=Path(d)/"A",Path(d)/"B"
        rf=Radio(4)
        start=1
        try:
            astamp=64
            observed_b=1024
            assert compile_report(astamp,64,relation,cap,start,direct) is not None
            post(a,19,astamp,source_map[astamp])
            post(b,19,astamp,source_map[astamp])
            A,q,trace=do(a,0,astamp,cap,start,rf,2)
            assert A
            if kind=="normal":
                B,q,tr=do(b,1,astamp,cap,q,rf,5)
                change=None
            elif kind=="stale":
                # Wrong consumer ignores that the current authority changed the
                # frame identity. This is a negative, not an authorized fallback.
                post(b,19,observed_b,source_map[observed_b])
                B,q,tr=do(b,1,observed_b,cap,q,rf,5)
                change="unchecked"
            else:
                assert kind in ("inspect","retire","local","local-retire")
                can_keep,new_cut=amendment(b,kind in ("inspect","local"))
                assert new_cut==observed_b
                if kind.startswith("local"):
                    # Different interface: a private peek that does not
                    # replace the old frame; bank makes actual charge visible
                    # to owner B before it commits to the new source.
                    candidate=Path(d)/"fresh"
                    post(candidate,19,observed_b,source_map[observed_b])
                    feasible=check_output([sys.executable,"-B",str(HERE/"joined.py"),"peek",
                                          str(candidate),str(cap),str(q)],text=True).strip()
                    v=q if feasible=="true" else None
                else:
                    v=suffix_report((astamp,new_cut),relation,cap,start,q,direct)
                # This branch permits keeping the protected original frame law
                # only; the new local acquisition is not forced on old duties.
                change="new" if v is not None else "keep" if can_keep else "owed"
                if change=="owed":B,tr=False,[]
                else:
                    old=observed_b if change=="new" else astamp
                    if change=="new":post(b,19,old,source_map[old])
                    B,q,tr=do(b,1,old,cap,q,rf,5)
            assert rf.send("0.875","Side","Far",b"G")[:3]==(1,1,b"G")
            return change,A,B,q,trace,tr,rf.tape
        finally:rf.close()

def check():
    rows=[samples(m) for m in (0,1,2)]
    assert all(t[0][0]==64 and t[1][0]==1024 for t in rows)
    assert [(a[2],b[2]) for a,b in rows]==[(0,0),(1,1),(1,0)]
    n=0
    for cap,source,kind in product((1,2),range(3),("normal","stale","inspect","retire","local","local-retire")):
        z=exercise(rows,kind,cap,source)
        assert z==exercise(rows,kind,cap,source,True)
        assert z[2] == (not (cap==1 and ((source==2 and kind=="stale") or (source!=0 and kind=="retire") or (source==2 and kind=="local-retire"))))
        if kind in ("inspect","retire"):
            assert z[0]==("new" if cap==2 or source==0 else "keep" if kind=="inspect" else "owed")
        if kind.startswith("local"):
            assert z[0]==("new" if cap==2 or source!=2 else "keep" if kind=="local" else "owed")
        n+=2
    print(n,"joined actual source pose, separately bound local schedules, physical work and charged radio runs")
    print("holding the same capture is sufficient; substituting a new cut can create the failing cross pair")
if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]=="amend":
        with sqlite3.connect(sys.argv[2]) as c:
            c.execute("create table scope(old_live integer,new_cut integer)")
            c.execute("insert into scope values (?,1024)",(int(sys.argv[3]),))
    elif len(sys.argv)>1 and sys.argv[1]=="peek":
        _,_,path,cap,q=sys.argv;cap,q=int(cap),int(q)
        for d in borrowed_schedule(path,19,1024):
            q=min(cap,q+d)
            if q<0:break
        print("true" if q>=0 else "false")
    elif len(sys.argv)>1:print(json.dumps(borrowed_schedule(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))))
    else:check()
