"""Layout-local evidence plus controlled receiver relocation in two published SDFs."""
from map_family_probe import *
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from radio_io import Radio
A,B,F=(0,0),(4,2),(4,1)
PANEL=((3,0),(4,0))
C,E=12,33
PAIR=(0,1)
MOUNT=(1,0)
LOSS=(F,B)

def graph_law(k,m):
    return frozenset(edge(p,q) for p in nodes for q in adj(k,p) if p<q and m and
                     block(p,q,(panel(PANEL),),R))
def visible(k,q,b,outage):
    return q in vis(k,b) and not (outage and (q,b)==LOSS)
def after(k,b,t,blocked,loss):
    d=bfs(k,MOUNT,b)
    ret=bfs(k,A,b,blocked)
    opts=[(t+d[q]+1+ret[q],t+d[q],q) for q in d if q in ret and visible(k,q,b,loss) and q!=A
          and t+d[q]+1<=C and t+d[q]+1+ret[q]<=E]
    return min(opts,default=None)
def direct(k,b,t,blocked,loss):
    out={MOUNT};opts=[]
    for clock in range(t,C):
        for q in out:
            if q==A or not visible(k,q,b,loss):continue
            tail={q}
            for fin in range(clock+1,E+1):
                if A in tail:
                    opts.append((fin,clock,q));break
                tail|={v for p in tuple(tail) for v in adj(k,p) if v!=b and edge(p,v) not in blocked}
        out|={v for p in tuple(out) for v in adj(k,p) if v!=b}
    return min(opts,default=None)
def route(k,a,q,b,removed):
    d=bfs(k,q,b,removed);ans=[a]
    while ans[-1]!=q:
        last=ans[-1]
        ans.append(min(v for v in adj(k,last) if edge(last,v) not in removed and d.get(v)==d[last]-1))
    return tuple(ans)

def run(actual,panel_on_commit,link_drop,may_move,version_notice=True):
    ma=MAZES[actual];r=Radio(1)
    with TemporaryDirectory() as loc:
        db=Path(loc)/"two.sqlite"
        try:
            with sqlite3.connect(db) as con:
                con.executescript("""
                   create table receiver(x integer,y integer,epoch integer); insert into receiver values(4,2,0);
                   create table reservation(stay integer); create table receipt(key text primary key, mount text);
                   create table closed(yes integer);
                   create trigger no_move before update on receiver when (select stay from reservation)=1
                     begin select raise(abort,'old appointment pins receiver');end;
                   create trigger no_panel before insert on closed when not exists(select 1 from receipt)
                     begin select raise(abort,'no confirmed custody');end;
                   create table local_map(actor text, x integer, y integer, occupancy text,
                     primary key(actor,x,y));""")
                con.execute("insert into reservation values(?)",(int(not may_move),))
            def read(actor,p,closed=()):
                # The private simulator supplies local observation, never its selected layout file.
                actual_scene=ma.boxes+tuple(closed)
                obs=tuple(sorted(q for q in nodes if sum(abs(a-b) for a,b in zip(p,q))==1
                                     and not block(p,q,actual_scene,R)))
                with sqlite3.connect(db) as con:
                    con.execute("insert or replace into local_map values(?,?,?,?)",(actor,*p,str(obs)))
                return obs
            source=r.send(".125","A","J",b"Q");assert source[2]==b"Q"
            assert MOUNT in read("J",A)
            bs=read("B",B)
            b=B
            if F in bs:
                with sqlite3.connect(db) as con:
                    try:con.execute("update receiver set x=?,y=?,epoch=1",F)
                    except sqlite3.IntegrityError:assert not may_move
                    else:b=F
            if b!=B:assert not block(B,b,ma.boxes,R)
            # The receiver's conditional move is preinstalled. A separately
            # provided held authority bit describes permission, not hidden pose.
            sensed=read("J",MOUNT)
            candidates=[k for k in PAIR if adj(k,MOUNT)==sensed]
            assert len(candidates)==1
            k,=candidates # data-derived; no filename or simulation world index
            predicted=F if may_move and F in adj(k,B) else B
            assert predicted==b
            # A declared source scope supplies the two scheduled physical/
            # contact effects by a paid message before committing to a site.
            fbytes=bytes([2*panel_on_commit+link_drop])
            notice=r.send("2","C","J",fbytes,not version_notice)[2]
            # Either a timely source notice or the full admitted envelope.
            # The effect only removes edges and the link only disables one
            # site, so the joint worst member is an exact common test here.
            closure,drop=divmod(notice[0],2) if notice is not None else (1,1)
            removed=graph_law(k,closure)
            plan=after(k,predicted,1,removed,drop)
            assert plan==direct(k,predicted,1,removed,drop)
            finish=1
            if plan:
                expected,t,q=plan
                out=route(k,MOUNT,q,predicted,())
                assert 1+len(out)-1==t
                for i,j in zip(out,out[1:]):assert j in read("J",i) and j!=b
                assert visible(actual,q,b,link_drop)
                assert r.send(str(4+t+.125),"J","B",b"Q",not visible(actual,q,b,link_drop))[2]==b"Q"
                assert r.send(str(4+t+.5),"B","J",b"K")[2]==b"K"
                with sqlite3.connect(db) as con:
                    con.execute("insert into receipt values('Q',?)",(str(b),))
                    con.execute("insert into closed values(?)",(panel_on_commit,))
                turn=route(k,q,A,predicted,removed)
                for i,j in zip(turn,turn[1:]):assert j in read("J",i,(panel(PANEL),) if panel_on_commit else ())
                finish=t+len(turn)
                assert finish==expected<=E
            else:
                assert A in read("J",MOUNT)
                finish+=1
                with sqlite3.connect(db) as con:
                    assert con.execute("select count(*) from receipt").fetchone()==(0,)
            assert r.send("55","Side","Far",b"G")[2]==b"G"
            return plan,finish,b
        finally:r.close()

def main():
    assert adj(0,A)==adj(1,A) and adj(0,MOUNT)!=adj(1,MOUNT)
    n=0
    for k,m,s,a,v in product(PAIR,(0,1),(0,1),(0,1),(0,1)):
        z=run(k,m,s,a,v)
        assert bool(z[0])==bool(not k or a or (v and not (m and s))),(k,m,s,a,v,z)
        n+=1
    assert run(1,1,1,True)[1:]==(15,F)
    assert run(0,1,1,True)[1:]==(31,B)
    assert run(1,1,1,True,False)[1:]==(15,F)
    assert run(0,1,1,False,False)[1:]==(31,B)
    print(n,"native traces over two pinned layouts with actual independent local adjacency views")
    print("layout 1 admits either fault at fixed berth; together require a lawful one-move receiver relocation")
    print("layout 0 still egresses by 31 without receiver motion; layout 1 egresses by 15 after relocation")
if __name__=="__main__":main()
