"""A scope expansion must earn new physical support, not reuse an old release."""
from contextlib import contextmanager
from itertools import product
from future_route_release import (Radio,Path,TemporaryDirectory,sqlite3,adj,A,edge,bfs,
    panel,block,R,contact,K,PORT,NEXT,E,SHAPE,BASE,Source,Residual,use)

class Writer(Source):
    def __init__(self,db,until,reverse,mode):
        self.db=db
        self.c=None
        self.until=until
        self.reverse=reverse
        self.mode=mode
        super().__init__(("panel",E),(Residual(("init",),None),),20,False,
                         self.tx,None,lambda:None)
        with self.tx():
            self.c.executescript("""
              create table position(x int,y int); insert into position values(0,0);
              create table past_exit(cut int primary key);
              create table clearance(cut int primary key);
              create table diagnostic(value blob);
              create table grant_(cut int primary key);
              create table claims(acquire int primary key,clear int);
              create table reversals(cut int primary key);
              create table binds(cut int primary key);
              create table moves(cut int primary key,x int,y int);
              create trigger immutable_receipt before delete on binds
                 begin select raise(abort,'historical result'); end;
              create trigger immutable_receipt_update before update on binds
                 begin select raise(abort,'historical result'); end;
              create trigger no_install_through_claim before insert on binds
                 when exists(select 1 from claims where clear is null)
                 begin select raise(abort,'live edge claim'); end;
              create trigger no_cross_without_grant before insert on moves
                 when new.cut>10 and not exists(select 1 from grant_ where cut<new.cut)
                 begin select raise(abort,'missing revision'); end;
            """)
    @contextmanager
    def tx(self,zero=False):
        with sqlite3.connect(self.db,timeout=0 if zero else 5) as c:
            c.execute("begin immediate")
            self.c=c
            try:yield c
            finally:self.c=None
    @staticmethod
    def live(c):
        return bool(c.execute("select 1 from binds where not exists(select 1 from reversals)").fetchone())
    def context(self,cut):
        c=self.c
        (last,)=c.execute("select max(cut) from past_exit").fetchone()
        row=c.execute("select clear from claims").fetchone()
        already=c.execute("select 1 from binds").fetchone() is not None
        if row:last=row[0]
        self.residuals=(Residual(("shared-edge",),None if already else last,("exit",10)),)
        return super().context(cut)
    def execute(self,ctx,action,cut):
        self.c.execute("insert into binds values(?)",(cut,))
        return cut
    def qualify_release(self):
        # The original scope contained no return. The release at 20 is sound;
        # admission of a future return is not inferred from this record.
        def apply():
            self.c.execute("insert into clearance values(20)")
            return 20
        with self.tx() as c:
            (last,)=c.execute("select max(cut) from past_exit").fetchone()
            assert not c.execute("select 1 from grant_").fetchone()
        # Immutable historical exit, no outstanding reentry, and this call
        # is before any binding dispatch or amendment to the initial scope.
        src=Source(("initial-no-recall",E),(Residual(("initial",),last),),
                   20,False,self.tx,apply,lambda:None)
        assert use(src,20)[0]==20
    def move(self,to,t):
        with self.tx() as c:
            p=c.execute("select x,y from position").fetchone()
            boxes=BASE+((SHAPE,) if self.live(c) else ())
            if to not in adj(K,p) or block(p,to,boxes,R):return False
            c.execute("insert into moves values(?,?,?)",(t,*to))
            c.execute("update position set x=?,y=?",to)
            if t==10:c.execute("insert into past_exit values(10)")
            else:c.execute("update claims set clear=? where clear is null",(t,))
            return True
    def admit(self,recall_due,race):
        with self.tx() as c:
            if not c.execute("select 1 from grant_").fetchone():return ("no-received-grant",None)
            if self.live(c):
                if not self.reverse:return ("no-undo-authority",None)
                if self.until>=40:return ("panel-continuity-owed",None)
                if recall_due<60:return ("undo-too-late",None)
                # Native geometry cannot be crossed at the reversal cut;
                # removal is an effect, logged separately from the prior receipt.
                c.execute("insert into reversals values(40)")
                due=60
            else:
                due=50
            if self.mode=="snapshot":return ("plan",due)
            if race:
                # Independent source attempts an actual write while the query
                # and acquisition are in progress; the read is not the fence.
                try:
                    with sqlite3.connect(self.db,timeout=0) as other:
                        other.execute("begin immediate")
                        other.execute("insert into binds values(45)")
                except sqlite3.OperationalError as e:
                    assert e.sqlite_errorcode==sqlite3.SQLITE_BUSY
                else:raise AssertionError("crossed the authority transaction")
            assert not self.live(c)
            c.execute("insert into claims values(40,null)")
            return ("plan",due)

def run(first,until,reverse,recall_due,drop,mode="atomic"):
    radio=Radio(1)
    try:
        with TemporaryDirectory() as d:
            g=Writer(Path(d)/"world.sqlite",until,reverse,mode)
            assert g.move(PORT,10)
            g.qualify_release()
            assert radio.send("2.04","B","Far",b"G")[2]==b"G"
            with g.tx() as c:c.execute("insert into diagnostic values(?)",(b"G",))
            # Original release is already recorded. Binding may happen from
            # the previously released queue before or after the new notice.
            if first==30:assert use(g,30)[0]==30
            assert contact(NEXT,PORT,BASE+((SHAPE,) if first==30 else ()))
            heard=radio.send("3.125","C","J",b"R",drop)[2]
            if heard is not None:
                with g.tx() as c:c.execute("insert into grant_ values(32)")
            if first==35:assert use(g,35)[0]==35
            status,t=g.admit(recall_due,first==45 and not drop)
            if first==45:use(g,45)
            if t is not None:status="complete" if g.move(A,t) else "blocked"
            if first>=45:use(g,55)
            use(g,70)
            with g.tx() as c:
                (bound,)=c.execute("select cut from binds").fetchone()
                undo=c.execute("select cut from reversals").fetchone()
                assert c.execute("select * from diagnostic").fetchall()==[(b"G",)]
                assert c.execute("select * from clearance").fetchall()==[(20,)]
                assert c.execute("select * from past_exit").fetchall()==[(10,)]
                assert c.execute("select * from moves").fetchall()==[(10,*PORT)]+(
                       [(t,*A)] if status=="complete" else [])
                expected_claim=[(40,t)] if status=="complete" and mode=="atomic" else []
                assert c.execute("select * from claims").fetchall()==expected_claim
                assert g.live(c)==(not undo)
                assert bound<=55
                if undo:assert bound==first and until<undo[0] and reverse
                return status,t,bound,undo

    finally:radio.close()

def reference(first,until,reverse,deadline,lost):
    # Independent reachability using earlier/mature physical bindings; no
    # shared residuals, policy decisions, or SQLite observations.
    if lost:return "no-received-grant",None,first,None
    if first<40:
        if not reverse:return "no-undo-authority",None,first,None
        if until>=40:return "panel-continuity-owed",None,first,None
        if deadline<60:return "undo-too-late",None,first,None
        return "complete",60,first,(40,)
    return "complete",50,max(55,first),None

def check():
    assert bfs(K,PORT,None,(E,))[A]==29
    assert adj(K,PORT) and not block(PORT,A,BASE,R) and block(PORT,A,BASE+(SHAPE,),R)
    rows=list(product((30,35,45,55),(35,65),(False,True),(50,60),(False,True)))
    for row in rows:assert run(*row)==reference(*row),row
    assert run(45,35,False,50,False,"snapshot")[:3]==("blocked",50,45)
    assert run(30,35,True,60,False)==("complete",60,30,(40,))
    assert run(30,65,True,60,False)==("panel-continuity-owed",None,30,None)
    print(f"{len(rows)} native-cave runs with a matched reference: late scope expansion uses current exclusive support")
    print("same historical receipt: reachable by qualified reversal after checkpoint, not while continuity is owed")
    print("snapshot-only race blocks; matched ordinary guard agrees; geometry detour is 29 moves")

if __name__=="__main__":check()
