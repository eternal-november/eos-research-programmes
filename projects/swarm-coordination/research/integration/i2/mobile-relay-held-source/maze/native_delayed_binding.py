"""Delayed admitted binding from an old physical cave contact."""
from layout_relocation import *
from delayed_binding_probe import cutoff

K=2
PROBE=(2,1); OLD_FIX=F; NEW_FIX=B; NEXT=(4,0); READ=(2,0)
EDGE=edge((3,1),(4,1));WALL=panel(EDGE)
SHUT_AT=4;MAX_C=10;MAX_E=16
SUPPORTS=(((0,2),(2,0)),tuple(product((0,2),repeat=2)))

class Writes:
    def __init__(self,db,offset,lag,will_bind):
        self.db=db;self.due=3+offset+lag;self.admission=3+offset;self.off=offset
        self.will=will_bind;self.matured=False
        with sqlite3.connect(db) as c:
            c.executescript("""
              create table aperture(open integer);insert into aperture values(1);
              create table posted(id text primary key, transport integer);
              create table ticket(id text primary key, at_old_cut integer, state text);
              create table retire(id text primary key, scope integer);
              create table interior(id text primary key, result text, tick integer);
              create table replacement(id text primary key, result text, tick integer);
              create table panel(tick integer primary key, scope integer);
              create trigger old_effect before insert on interior
                when not exists(select 1 from ticket where id=new.id and state='admitted')
                  or exists(select 1 from retire where id=new.id)
                begin select raise(abort,'old custody is not enabled');end;
              create trigger local_admit before insert on ticket
                when new.at_old_cut>=4 or not exists(select 1 from posted where id=new.id)
                  or exists(select 1 from retire where id=new.id)
                begin select raise(abort,'old writer admission is closed');end;
              create trigger wall_requires_old before insert on panel
                when not exists(select 1 from interior where tick=new.tick)
                begin select raise(abort,'panel is not bound by actual old custody');end;""")
    def submit(self):
        with sqlite3.connect(self.db) as c:
            assert c.execute("select open from aperture").fetchone()==(1,)
            c.execute("insert into posted values('job',3)")
    def advance(self,t):
        if t==self.admission:
            with sqlite3.connect(self.db) as c:
                if not c.execute("select 1 from retire").fetchone():
                    c.execute("insert into ticket values('job',?,'admitted')",(t-self.off,))
        if t==self.due:
            with sqlite3.connect(self.db) as c:
                q=c.execute("select state from ticket").fetchone()
                if q==("admitted",):
                    if self.will:
                        c.execute("insert into interior values('job','old-exact',?)",(t,))
                        c.execute("insert into panel values(?,1)",(t,))
                    c.execute("update ticket set state=?",( "finished" if self.will else "failed",))
    def certificate(self,t,mode,support):
        with sqlite3.connect(self.db) as c:
            c.execute("begin immediate")
            found=c.execute("select result,tick from interior where id='job'").fetchone()
            if mode in ("seal","fence"):c.execute("update aperture set open=0")
            if found:return b"K"
            if mode=="seal":
                # One effect authority excludes any unresolved buffered
                # disposition that could later act for this exact ID.
                c.execute("insert into retire values('job',1)")
                c.execute("update ticket set state='cancelled' where state='admitted'")
                return b"N"
            if mode in ("sample","fence"):return b"N"  # truthful now, not final
            if t>=cutoff(SHUT_AT,support):
                # The modeled source authority is complete up to this cut:
                # the exact ID either settled (handled above) or its last
                # admissible effect instant passed. No live omitted queue.
                assert self.due<t
                assert c.execute("select state from ticket where id='job'").fetchone()==("failed",)
                self.matured=True
                return b"N"
            return b"U"
    def walls(self):
        with sqlite3.connect(self.db) as c:return MAZES[K].boxes+((WALL,) if c.execute("select 1 from panel").fetchone() else ())
    def result(self):
        with sqlite3.connect(self.db) as c:
            return (c.execute("select result,tick from interior").fetchall(),
                    c.execute("select result,tick from replacement").fetchall())
    def replace(self,t):
        with sqlite3.connect(self.db) as c:c.execute("insert into replacement values('job','new-exact',?)",(t,))

def contact(p,q,wall):
    return (sum((x-y)**2 for x,y in zip(xy(p),xy(q)))<=25 and not block(p,q,wall,Q(0)))

def experiment(e,lag,will,mode,support,erase=False,guard=True,installer=None):
    assert (e,lag) in support
    r=Radio(1)
    with TemporaryDirectory() as loc:
        W=Writes(Path(loc)/"source.sqlite",e,lag,will)
        try:
            # Carrier reaches the old endpoint while still in contact
            # with its old docking actuator. This is receipt of the request
            # but not the actual source-side physical custody.
            assert r.send(".125","A","J",b"Q")[2]==b"Q"
            assert contact(OLD_FIX,(4,3),W.walls())
            assert r.send("1.25","B","Far",b"G")[2]==b"G"
            out=route(K,A,PROBE,OLD_FIX,())
            assert len(out)==4 and all(not block(i,j,W.walls(),R) for i,j in zip(out,out[1:]))
            assert contact(PROBE,OLD_FIX,W.walls()) and not contact(PROBE,NEW_FIX,W.walls())
            assert r.send("3.125","J","B",b"Q")[2]==b"Q";W.submit()
            # This response is lost, before either policy can use a receipt
            # as evidence. It is matched across all source configurations.
            assert r.send("3.25","B","J",b"A",True)[2] is None
            W.advance(3)
            assert NEW_FIX in adj(K,OLD_FIX) and not block(OLD_FIX,NEW_FIX,W.walls(),R)
            if installer is not None:
                stepped=3
                def read(at,erased):
                    nonlocal stepped
                    for i in range(stepped+1,at):W.advance(i)
                    reply=W.certificate(at,"clock",support)
                    assert contact(PROBE,READ,W.walls())
                    got=r.send(str(at+.25),"C","J",reply,erased)[2]
                    W.advance(at);stepped=at
                    return got
                t,got=installer.query(read)
            else:
                t=cutoff(SHUT_AT,support) if mode=="clock" else (4 if mode!="late-seal" else 8)
                m="seal" if mode=="late-seal" else mode
                if mode=="early-clock":t=cutoff(SHUT_AT,support)-1;m="clock"
                for i in range(4,t):W.advance(i)
                # A watermark at t certifies effects strictly before t.
                reply=W.certificate(t,m,support)
                assert contact(PROBE,READ,W.walls())
                got=r.send(str(t+.25),"C","J",reply,erase)[2]
                W.advance(t)
            at=PROBE;outcome="pending";path=[]
            if got==b"K":
                # Do not reissue; qualified reply names the exact old receipt.
                outcome="old"
                dst=route(K,PROBE,A,NEW_FIX,(EDGE,))
                assert all(not block(x,y,W.walls(),R) for x,y in zip(dst,dst[1:]))
                path=list(dst);t+=len(dst)-1;at=dst[-1]
            if got==b"N":
                destination=route(K,PROBE,NEXT,NEW_FIX,())
                path=[at]
                for move in destination[1:]:
                    if block(at,move,W.walls(),R):
                        assert not guard
                        outcome="blocked";break
                    t+=1;W.advance(t);at=move;path.append(at)
                if at==NEXT:
                    assert (at,NEW_FIX)!=LOSS and contact(at,NEW_FIX,W.walls())
                    assert r.send(str(t+.625),"J","B",b"Q")[2]==b"Q"
                    t+=1
                    W.advance(t);W.replace(t)
                    final=W.result()
                    if final[0]:
                        # The two receipt writers were not serialized under
                        # this installed law. No safe return over the new wall.
                        assert not guard and len(final[1])==1
                        assert A not in bfs(K,at,NEW_FIX,(EDGE,))
                        outcome="duplicate-trapped"
                    else:
                        dst=route(K,at,A,NEW_FIX,())
                        assert all(not block(x,y,W.walls(),R) for x,y in zip(dst,dst[1:]))
                        path+=dst[1:]
                        t+=len(dst)-1;at=A
                        outcome="replacement"
            earlier,new=W.result()
            assert at==A or outcome in ("blocked","pending","duplicate-trapped")
            if guard:assert len(earlier)+len(new)<=1
            if outcome=="replacement":
                assert new==[("new-exact",t-6)] and not earlier
            if outcome=="old":assert earlier[0][0]=="old-exact" and not new
            if installer is not None:installer.finish(outcome,t)
            return outcome,t,tuple(path),tuple(earlier+new)
        finally:r.close()

def exact_reference(disclosed_at):
    # Forward reachable positions, not the predecessor's chosen path.
    # With neither more authority nor another receiver, a commitment
    # cannot begin before the authoritative result is present.
    wall=MAZES[K].boxes; candidates=[]
    # Give the comparator every physical read site at that instant,
    # even those a particular prefix might not have reached. Thus it
    # cannot lose merely because the implementation waits at PROBE.
    x={p for p in nodes if p!=NEW_FIX and contact(p,READ,wall)}
    def step(states):
        return states|{v for u in states for v in nodes if v!=NEW_FIX
            and sum(abs(a-b) for a,b in zip(u,v))==1 and not block(u,v,wall,R)}
    for t in range(disclosed_at,disclosed_at+9):
        for q in x:
            if (q,NEW_FIX)==LOSS or not contact(q,NEW_FIX,wall):continue
            y={q}
            for dur in range(9):
                if A in y:
                    candidates.append((t+1,t+1+dur));break
                y=step(y)
        if candidates:return min(candidates)
        x=step(x)
    raise AssertionError("no reference schedule")

def check():
    walls=MAZES[K].boxes
    assert frozenset(edge(p,q) for p in nodes for q in adj(K,p) if p<q and block(p,q,(WALL,),R))=={EDGE}
    assert NEXT in bfs(K,PROBE,NEW_FIX) and NEXT not in bfs(K,PROBE,NEW_FIX,(EDGE,))
    c0,e0=exact_reference(6)
    c1,e1=exact_reference(8)
    assert (c0,e0,c1,e1)==(10,16,12,18)
    assert c0==MAX_C and e0==MAX_E and c1>MAX_C and e1>MAX_E
    n=0
    for S in SUPPORTS:
        for e,lag in S:
            for will,mode,erase in product((False,True),("seal","late-seal","clock"),(False,True)):
                o,t,_,seen=experiment(e,lag,will,mode,S,erase)
                if erase:assert o=="pending"
                elif mode=="seal":
                    # Only effects strictly before the read can win.
                    assert o==("old" if will and 3+e+lag<4 else "replacement")
                elif will:assert o=="old"
                else:
                    assert o=="replacement"
                    when=8 if mode=="late-seal" else cutoff(SHUT_AT,S)
                    assert seen==(("new-exact",when+4),) and t==when+10
                n+=1
    for S in SUPPORTS:
        for e,lag in S:
            for will in (False,True):
                o,t,_,facts=experiment(e,lag,will,"early-clock",S)
                mature_before=3+e+lag<cutoff(SHUT_AT,S)-1
                assert o==("old" if will and mature_before else "pending")
                if will:assert facts[0][0]=="old-exact"
                n+=1
    for mode in ("sample","fence"):
        bad=experiment(2,2,True,mode,SUPPORTS[1],guard=False)
        assert bad[0]=="duplicate-trapped" and len(bad[-1])==2
        blocked=experiment(0,2,True,mode,SUPPORTS[1],guard=False)
        assert blocked[0]=="blocked" and len(blocked[-1])==1
        n+=2
    print(n,"native joined held-in runs: late old binding can block or duplicate the same fallback")
    print("serialized retirement or complete mature history gives a safe result; censored qualification remains pending")
    print("same clock/lag marginals: exact replacement custody/egress 10/16 vs 12/18")
if __name__=="__main__":check()
