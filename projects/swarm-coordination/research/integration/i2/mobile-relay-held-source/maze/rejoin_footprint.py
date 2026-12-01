"""Independent duty, retargeted effect, and held physical dependency."""
from native_delayed_binding import *

def footprint(x):
    shape=panel(x)
    return frozenset(edge(p,q) for p in nodes for q in adj(K,p) if p<q and block(p,q,(shape,),R))
OUT=route(K,PROBE,NEXT,NEW_FIX,())
BACK=route(K,NEXT,A,NEW_FIX,())
PROTECTED=frozenset(edge(p,q) for path in (OUT,BACK) for p,q in zip(path,path[1:]))
SAFE=next(x for p in reversed(nodes) for q in adj(K,p) if q<p and (x:=edge(p,q)) not in PROTECTED
    and footprint(x)=={x}
    and all(not block(u,v,(panel(x),),Q(0)) for u,v in ((A,READ),(PROBE,READ),(NEW_FIX,(4,3)),(NEXT,NEW_FIX))))

class Gate:
    def __init__(self,p,mode):
        self.db=p;self.mode=mode
        with sqlite3.connect(p) as c:
            c.executescript("""
                create table held(edge text primary key);
                create table pending(id text primary key, current_edge text);
                create table effect(id text primary key, edge text, cut integer);
                create table cleared(edge text, cut integer);
                create table delivered(id text primary key, cut integer);
                create table old_final(id text primary key);
                insert into old_final values('binding');
                insert into delivered values('existing-diagnostic',0);
                """)
            c.execute("insert into pending values('secondary',?)",(repr(SAFE),))
            if mode in ("exact","blanket","settlement-release","stale"):
                c.executemany("insert into held values(?)",((repr(x),) for x in PROTECTED))
        self.current=SAFE
    def retarget(self,new):
        with sqlite3.connect(self.db) as c:
            c.execute("begin immediate")
            if c.execute("select 1 from effect where id='secondary'").fetchone():return "already-bound"
            c.execute("update pending set current_edge=?",(repr(new),))
        self.current=new
        return "updated"
    def effect(self,t):
        with sqlite3.connect(self.db) as c:
            c.execute("begin immediate")
            if c.execute("select 1 from effect where id='secondary'").fetchone():return
            physical=c.execute("select current_edge from pending where id='secondary'").fetchone()[0]
            assert physical==repr(self.current)
            if self.mode=="duty":overlap=False
            elif self.mode=="blanket":overlap=bool(c.execute("select 1 from held").fetchone())
            else:
                chosen=SAFE if self.mode=="stale" else self.current
                touched=footprint(chosen)
                assert touched=={chosen}
                overlap=any(c.execute("select 1 from held where edge=?",(repr(x),)).fetchone() for x in touched)
            if not overlap:
                c.execute("insert into effect values('secondary',?,?)",(physical,t))
    def mark_delivery(self,t):
        with sqlite3.connect(self.db) as c:
            c.execute("insert into delivered values('binding',?)",(t,))
            if self.mode=="settlement-release":c.execute("delete from held")
    def clear(self,e,t,future):
        if self.mode=="blanket":return
        with sqlite3.connect(self.db) as c:
            if e not in future and c.execute("delete from held where edge=?",(repr(e),)).rowcount:
                c.execute("insert into cleared values(?,?)",(repr(e),t))
    def home(self):
        with sqlite3.connect(self.db) as c:c.execute("delete from held")
    def walls(self):
        with sqlite3.connect(self.db) as c:
            s=c.execute("select edge from effect").fetchone()
        assert not s or s[0]==repr(self.current)
        return MAZES[K].boxes+((panel(self.current),) if s else ())
    def result(self):
        with sqlite3.connect(self.db) as c:
            assert c.execute("select cut from delivered where id='existing-diagnostic'").fetchone()==(0,)
            assert c.execute("select id from old_final").fetchone()==("binding",)
            row=c.execute("select cut from effect").fetchone()
            hold=c.execute("select cut from cleared where edge=?",(repr(EDGE),)).fetchall()
            return (row[0] if row else None,tuple(x[0] for x in hold))

def run(mode,retarget,show=True,receive_at=5):
    r=Radio(1)
    with TemporaryDirectory() as tmp:
        g=Gate(Path(tmp)/"authority.sqlite",mode)
        try:
            assert r.send(".125","A","J",b"Q")[2]==b"Q"
            assert contact(PROBE,READ,g.walls())
            msg=r.send("4.125","C","J",b"N",not show)[2]
            t=4;p=PROBE
            def update(t):
                if t==receive_at:
                    assert contact(A,READ,g.walls())
                    got=r.send(str(t+.19),"A","C",b"R",not retarget)[2]
                    if got:
                        effect=g.retarget(EDGE)
                        assert effect==("updated" if t==5 or mode=="blanket" else "already-bound")
                if t==6:
                    assert contact(NEW_FIX,(4,3),g.walls())
                    assert r.send("6.25","B","Far",b"G")[2]==b"G"
                if t>=6:g.effect(t)
            if msg is None:
                for i in range(5,15):update(i)
                cut,holds=g.result()
                return "unknown",cut,holds
            steps=[(u,v,0) for u,v in zip(OUT,OUT[1:])]                 +[(NEXT,NEXT,1)] +[(u,v,0) for u,v in zip(BACK,BACK[1:])]
            for i,(u,v,send) in enumerate(steps):
                assert p==u
                if send:
                    assert contact(NEXT,NEW_FIX,g.walls())
                    assert r.send(str(t+.625),"J","B",b"Q")[2]==b"Q"
                elif block(u,v,g.walls(),R):
                    assert retarget and mode not in ("exact","blanket")
                    for k in range(t+1,15):update(k)
                    cut,holds=g.result()
                    return "blocked",cut,holds
                p=v;t+=1
                if send:g.mark_delivery(t)
                elif p!=u:
                    rem={edge(a,b) for a,b,z in steps[i+1:] if a!=b}
                    g.clear(edge(u,v),t,rem)
                update(t)
            assert p==A and t==14
            g.home();g.effect(t)
            cut,holds=g.result()
            return "home",cut,holds
        finally:r.close()

def reference():
    """Enumerate reachable motions and sends without assuming OUT or BACK."""
    # The tree disconnects the accepting near-dock side when the shared
    # edge is withdrawn, so protection must cover its last needed crossing.
    q={(PROBE,0,0)}
    score=[]
    for t in range(4,15):
        nxt=set()
        for p,receipt,last_edge in q:
            if p==A and receipt:score.append((receipt,last_edge,t))
            if not receipt and (p,NEW_FIX)!=LOSS and contact(p,NEW_FIX,MAZES[K].boxes):
                nxt.add((p,t+1,last_edge))
            nxt.add((p,receipt,last_edge))
            for v in nodes:
                if v!=NEW_FIX and sum(abs(i-j) for i,j in zip(p,v))==1 and not block(p,v,MAZES[K].boxes,R):
                    nxt.add((v,receipt,t+1 if edge(p,v)==EDGE else last_edge))
        q=nxt
    return min(score)

def check():
    assert EDGE in PROTECTED and SAFE not in PROTECTED
    assert footprint(EDGE)=={EDGE}
    assert reference()==(8,10,14)
    for mode,change in product(("duty","stale","settlement-release","blanket","exact"),(False,True)):
        obs=run(mode,change)
        if not change:
            assert obs[:2]==("home",14 if mode=="blanket" else 6)
        elif mode=="blanket":assert obs[:2]==("home",14)
        elif mode=="exact":assert obs==("home",10,(10,))
        elif mode=="settlement-release":assert obs[:2]==("blocked",8)
        else:assert obs[:2]==("blocked",6)
    assert run("exact",True,False)==("unknown",None,())
    assert run("exact",True,receive_at=7)==("home",6,(10,))
    print("12 native traces: source rejoin retargets another job into an already-held passage")
    print("matched scoped physical hold releases at cut 10, versus apparent settlement 8 or all-at-home 14")
    print("unrelated target proceeds at 6 under exact hold; native diagnostic survives every arm")
if __name__=="__main__":check()
