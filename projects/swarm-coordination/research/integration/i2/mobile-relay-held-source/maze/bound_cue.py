"""One source-committed radio token must arrive before the live contact split."""
from itertools import product
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import sqlite3,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from radio_io import Radio
from bifurcation import back
from world import *

HERE=Path(__file__).resolve().parent
A=(0,0);B=(2,6);P=(2,0)
COMMON=(A,(1,0),P)
PANELS=(((0,0),(0,1)),((0,0),(1,0)))
MODES=tuple(mask(x) for x in PANELS)
V=tuple(p for p in nodes if p not in (A,B) and not block(p,B,walls,Q(0))
        and sum((a-b)**2 for a,b in zip(xy(p),xy(B)))<=25)
D=17

def choose(p,t,hold,law,direct=False):
    out=back(p,(),B)
    if direct:
        pos={p}
        options=[]
        for dt in range(D-t):
            for c in sorted(pos & set(V)):
                if t+dt+1>D:continue
                stops=[]
                for m in law:
                    u={c};spent=0
                    while A not in u and t+dt+1+spent<hold:
                        u|={y for z in tuple(u) for y in base[z] if y!=B and edge(z,y) not in m}
                        spent+=1
                    if A not in u:break
                    stops.append(spent)
                if len(stops)==len(law):
                    options.append((t+dt+1+max(stops),t+dt,c))
            pos|={q for k in tuple(pos) for q in base[k] if q!=B}
        return min(options,default=None)
    to=[back(A,m,B) for m in law]
    return min(((t+out[k]+1+max(d[k] for d in to),t+out[k],k) 
        for k in V if k in out and all(k in d for d in to)
        and t+out[k]+1<=D and t+out[k]+1+max(d[k] for d in to)<=hold),default=None)

def path(x,y,mask):
    d=back(y,mask,B);p=[x]
    while p[-1]!=y:
        p.append(min(z for z in base[p[-1]] if d.get(z)==d[p[-1]]-1 and edge(p[-1],z) not in mask))
    return p

def withdraw(db):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        if c.execute("select leased from wall").fetchone()[0]:return "held"
        c.execute("update wall set epoch=epoch+1")
        return "expired"

def install(db):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        assert c.execute("select count(*) from ack").fetchone()[0]==1
        which,epoch,leased,applied=c.execute("select * from wall").fetchone()
        assert not applied and epoch==1
        c.execute("update wall set final=1")
        return which

def acceptance(db,msg):
    if msg not in (b"0",b"1"):return None
    k=int(msg)
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        assert c.execute("select epoch,which,final from wall").fetchone()==(1,k,0)
        c.execute("update wall set leased=1")
    return k

def run(world,hold,timing,shared,spare,direct):
    cap=1
    r=Radio(cap)
    with TemporaryDirectory() as td:
        db=Path(td)/"source"
        with sqlite3.connect(db) as c:
            c.executescript("create table wall(which int,epoch int,leased int,final int);"
                            "create table ack(msg text primary key);")
            c.execute("insert into wall values (?,1,0,0)",(world,))
        try:
            assert r.send("0.125","A","J",b"Q")[:3]==(1,1,b"Q")
            h=r.send("1.25","P","J",b"H",not spare)[2]==b"H"
            if shared:assert r.send("3","C","Far",b"X")[:3]==(1,1,b"X")
            if not h:
                assert r.send("38","Side","Far",b"G")[:3]==(1,1,b"G")
                return None,0,None,tuple(r.tape)
            prefix=list(COMMON)
            assert all(not block(a,b,walls,R) for a,b in zip(prefix,prefix[1:]))
            before=timing!="late"
            heard=None;current=None
            if before:
                m=r.send("3.5","C","J",bytes([48+world]) if timing=="valid" else b"S",
                         timing=="lost")
                heard=m[2]
                current=acceptance(db,heard)
                if current is not None:
                    ack=check_output([sys.executable,"-B",str(HERE/"bound_cue.py"),str(db),"withdraw"],text=True).strip()
                    assert ack=="held"
            law=(MODES[current],) if current is not None else MODES
            best=choose(P,2,hold,law,direct)
            route=prefix+((path(P,best[2],frozenset())[1:]) if best else [(1,0),A])
            assert all(not block(a,b,walls,R) for a,b in zip(route,route[1:]))
            if not before:
                heard=r.send("4.5","C","J",bytes([48+world]),block(A,route[3],walls,Q(0)) or
                           sum((u-v)**2 for u,v in zip(xy(A),xy(route[3])))>25)[2]
            finish=0
            if best:
                worst,at,site=best
                assert len(route)==at+1 and route[-1]==site
                assert r.send(str(at+1.625),"J","B",b"Q")[:3]==(1,1,b"Q")
                assert r.send(str(at+2.625),"B","J",b"K")[:3]==(1,1,b"K")
                with sqlite3.connect(db) as c:c.execute("insert into ack values('Q')")
                mode=int(check_output([sys.executable,"-B",str(HERE/"bound_cue.py"),str(db)],text=True))
                suffix=path(site,A,MODES[mode])
                scene=walls+(panel(PANELS[mode]),)
                assert all(not block(a,b,scene,R) for a,b in zip(suffix,suffix[1:]))
                finish=at+len(suffix)
                assert finish<=worst<=hold
            assert r.send("38","Side","Far",b"G")[:3]==(1,1,b"G")
            return best,finish,heard,tuple(r.tape)
        finally:r.close()

def main():
    assert choose(P,2,33,MODES) is None and choose(P,2,35,MODES)==(35,16,(4,6))
    n=0
    for w,h,t,shared,s in product(range(2),(33,35),("valid","late","stale","lost"),range(2),range(2)):
        z=run(w,h,t,shared,s,False)
        assert z==run(w,h,t,shared,s,True);n+=2
        ok=t=="valid" and not shared
        assert bool(z[0])==bool(s and (ok or h==35))
        if s and ok:assert z[1]==(33,27)[w]
        if s and t=="late" and h==33:assert z[2]==bytes([48+w])
    print(n,"native clock-cut paths, independent exact time-expanded direct agreement")
    print("anchored cue at cut two permits hold 33; actual late packet cannot recover this cut")
    print("qualified fallback at hold 35; stale scope and shared send capacity kept explicit")
if __name__=="__main__":
    if len(sys.argv)>2:print(withdraw(sys.argv[1]))
    elif len(sys.argv)>1:print(install(sys.argv[1]))
    else:main()
