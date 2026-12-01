"""A qualified past exit is not final under a live route-revision scope."""
from native_delayed_binding import contact,Radio,Path,TemporaryDirectory,sqlite3,adj,A,edge,bfs,MAZES,panel,block,R,Q,nodes
from contextlib import contextmanager
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"hold_release"))
from release import Source,Residual,use,exact_reply

K=0
PORT=(1,0);NEXT=(2,0)
E=edge(A,PORT)
SHAPE=panel(E)
BASE=MAZES[K].boxes
assert PORT in adj(K,A) and NEXT in adj(K,PORT) and bfs(K,PORT,None,(E,))[A]==29
assert frozenset(edge(x,y) for x in nodes for y in adj(K,x) if x<y and block(x,y,(SHAPE,),R))=={E}

class Changing(Source):
    def __init__(self,db,policy,after=True):
        self.db=db;self.c=None;self.policy=policy
        super().__init__(("edge",E),(Residual(("startup",),None),),2,after,self.boundary,None,lambda:None)
        with sqlite3.connect(db) as c:
            c.executescript("""
                create table old_exit(tick integer);
                create table position(x integer,y integer);
                insert into position values(0,0);
                create table moves(tick integer primary key, sx integer, sy integer, tx integer, ty integer);
                create table update_notice(kind text primary key, tick integer);
                create table returned(tick integer);
                create table installed(tick integer);
                create table diag(result text);
                create trigger require_motion before insert on returned
                    when not exists(select 1 from update_notice where kind='recall')
                    begin select raise(abort,'no actual recall branch');end;
                """)
    @contextmanager
    def boundary(self):
        with sqlite3.connect(self.db) as c:
            c.execute("begin immediate")
            self.c=c
            try:yield
            finally:self.c=None
    def context(self,t):
        assert self.c.in_transaction
        c=self.c
        if c.execute("select 1 from installed").fetchone():
            self.residuals=(Residual(("already-bound",),None),)
            return super().context(t)
        old,=c.execute("select tick from old_exit").fetchone()
        u=c.execute("select kind from update_notice").fetchone()
        ret=c.execute("select tick from returned").fetchone()
        if self.policy=="static" or u==("continue",):
            self.residuals=(Residual(("unchanged",),old,("old-exit",old)),)
        elif u==("recall",):
            self.residuals=(Residual(("recall",),ret[0] if ret else None,("old-exit",old)),)
        else:
            self.residuals=(Residual(("unchanged",),old,("old-exit",old)),Residual(("possible-recall",),None,("old-exit",old)))
        assert exact_reply(self.residuals)==("old-exit",old)
        return super().context(t)
    def execute(self,ctx,a,t):
        assert a=="release" and self.c.in_transaction
        self.c.execute("insert into installed values(?)",(t,))
        return t
    def boxes(self):
        with sqlite3.connect(self.db) as c:
            return BASE+((SHAPE,) if c.execute("select 1 from installed").fetchone() else ())
    def record(self,sql,row):
        with sqlite3.connect(self.db) as c:c.execute(sql,row)
    def move(self,to,t):
        with sqlite3.connect(self.db) as c:
            c.execute("begin immediate")
            p=c.execute("select x,y from position").fetchone()
            wall=BASE+((SHAPE,) if c.execute("select 1 from installed").fetchone() else ())
            if to not in adj(K,p) or block(p,to,wall,R):return False
            c.execute("insert into moves values(?,?,?,?,?)",(t,*p,*to))
            c.execute("update position set x=?, y=?",to)
            if t==1 and p==A and to==PORT:c.execute("insert into old_exit values(?)",(t,))
            if t==4 and p==PORT and to==A:c.execute("insert into returned values(?)",(t,))
            return True

def run(policy,recall,erased,after=True):
    rf=Radio(1)
    with TemporaryDirectory() as d:
        g=Changing(Path(d)/"guard.sqlite",policy,after)
        try:
            assert rf.send(".125","A","J",b"Q")[2]==b"Q"
            assert g.move(PORT,1)
            assert contact((3,0),(4,0),g.boxes())
            assert rf.send("2.04","B","Far",b"G")[2]==b"G"
            g.record("insert into diag values(?)",("old-done",))
            use(g,2)
            assert contact(NEXT,PORT,g.boxes())
            v=rf.send("3.125","C","J",b"R" if recall else b"C",erased)[2]
            # What the rover qualifies here is a typed active route, not a
            # hint inferred from a late or absent authority packet.
            if v is not None:g.record("insert into update_notice values(?,3)",("recall" if v==b"R" else "continue",))
            use(g,3)
            outcome="pending";done=None
            if v==b"R":
                if not g.move(A,4):
                    assert bfs(K,PORT,None,(E,))[A]==29
                    outcome="detour-misses"
                else:
                    outcome="done";done=4
            if v==b"C":
                assert g.move(NEXT,4)
                outcome="done";done=4
            use(g,4);use(g,5)
            with sqlite3.connect(g.db) as c:
                assert c.execute("select result from diag").fetchall()==[("old-done",)]
                assert c.execute("select tick from old_exit").fetchall()==[(1,)]
                moves=c.execute("select * from moves order by tick").fetchall()
                assert moves[0]==(1,*A,*PORT) and len(moves)==(2 if outcome=="done" else 1)
                e=c.execute("select tick from installed").fetchone()
                return outcome,done,e[0] if e else None
        finally:rf.close()

def deadline_refutation():
    # At cut 2 the two branches have the same observation and position.
    # No single choice serves both deadline-2 panel and deadline-4 recall
    # under the contracted control cut at PORT=the actual read location.
    good=[]
    for early_panel in (False,True):
        reach={PORT}
        wall=BASE+((SHAPE,) if early_panel else ())
        reach|={q for p in tuple(reach) for q in adj(K,p) if not block(p,q,wall,R)}
        if A in reach and early_panel:good.append(early_panel)
    assert not good

def check():
    deadline_refutation()
    for rec,er,after in product((False,True),repeat=3):
        old=run("static",rec,er,after);new=run("qualified",rec,er,after)
        assert old==( "pending" if er else "detour-misses" if rec else "done",None if er or rec else 4,2)
        assert new==("pending",None,None) if er else new==("done",4,(4 if after else 5) if rec else 3)
    print("16 native runs: the same actual old exit does not prove no future return")
    print("route amendment: held support permits custody and closure at 4; stale release leaves a 29-move detour")
if __name__=="__main__":check()
