from uniform_contact import *

def no_ack(H,cut=DEADLINE,end=HOLD):
    """Exact all-silent branch under independently suppressed confirmation.
    Transfer inputs are admissible in both unsettled and settled states and
    duplicate receipt attempts do not repeat the panel effect.
    """
    @cache
    def stage(p,t,states):
        settled=all(s for w,c,s in states)
        if settled:
            common=frozenset().union(*(MASK[w] for w,_,_ in states))
            d=back(A,common,B).get(p,10**4)
            return (("return",p,t),) if t+d<=end else None
        if t>=cut:return None
        if p in GEOM:
            H=tuple((w,c,s or p not in LOSSES[c]) for w,c,s in states)
            if H!=states:
                tail=stage(p,t+1,H)
                if tail is not None:return (("send",p,t),)+tail
        for q in (*base[p],p):
            if q!=B and all(not s or edge(p,q) not in MASK[w] for w,c,s in states):
                tail=stage(q,t+1,states)
                if tail is not None:return (("move",q,t),)+tail
        return None
    return stage(A,0,tuple((w,c,False) for w,c in H))

def held(H,cut=13,end=20):
    @cache
    def go(p,t,H):
        if all(s for _,_,s in H):
            d=back(A,(),B).get(p,10000)
            return (("return",p,t),) if t+d<=end else None
        if t>=cut:return None
        if p in GEOM:
            nxt=tuple((w,c,s or p not in LOSSES[c]) for w,c,s in H)
            if nxt!=H:
                tail=go(p,t+1,nxt)
                if tail is not None:return (("send",p,t),)+tail
        for q in (*base[p],p):
            if q==B:continue
            tail=go(q,t+1,H)
            if tail is not None:return (("move",q,t),)+tail
        return None
    return go(A,0,tuple((w,c,False) for w,c in H))

def run_hyp(w,c,acked,hold,arm,cut,end):
    """Native receipts plus independent actual-segment and write ordering checks."""
    from contingent_probe import adaptive
    H=((1,2),(2,3))
    r=Radio(1);p=A;t=0;seen=[]
    with TemporaryDirectory() as tmp:
        db=Path(tmp)/"plant.sqlite"
        try:
            with sqlite3.connect(db) as con:
                con.executescript("""
                create table receipt(id text primary key, cut integer not null);
                create table clearance(site text check(site='shelter'), cut integer not null);
                create table effect(mode integer, cut integer not null);
                create table law(hold integer check(hold in (0,1)));
                create trigger panel_guard before insert on effect
                when exists(select 1 from effect)
                  or not exists(select 1 from receipt where id='Q')
                  or ((select hold from law)=1 and not exists(select 1 from clearance))
                begin select raise(abort,'live source prerequisite');end;""")
                con.execute("insert into law values(?)",(hold,))
                try:con.execute("insert into effect values(?,0)",(w,))
                except sqlite3.IntegrityError:pass
                else:raise AssertionError("effect before custody")
            assert r.send(".125","A","J",b"Q")[2]==b"Q"
            policy=adaptive(H,cut,end) if arm=="acked" else (held if arm=="held" else no_ack)(H,cut,end)
            active=False
            def swept(q):
                scene=walls+((panel(P[w]),) if active else ())
                return p==q or (q in base[p] and not block(p,q,scene,R))
            if policy:
                for name,q,tm,*ws in policy:
                    assert tm==t
                    if name=="move":
                        assert swept(q);p=q;t+=1;continue
                    if name=="return":
                        if arm=="held":geom=frozenset()
                        else:geom=frozenset().union(*(MASK[z] for z,_ in H))
                        for x in route(p,A,geom)[1:]:
                            assert swept(x);p=x;t+=1
                        break
                    assert name=="send" and q==p and p in GEOM and t+1<=cut
                    ok=r.send(str(t+2.25),"J","B",b"Q",p in LOSSES[c])[2]==b"Q"
                    if ok:
                        with sqlite3.connect(db) as con:
                            changed=con.execute("insert or ignore into receipt values('Q',?)",(t+1,)).rowcount
                            if changed:
                                try:con.execute("insert into effect values(?,?)",(w,t+1))
                                except sqlite3.IntegrityError:
                                    assert hold
                                else:
                                    assert not hold;active=True
                        reply=r.send(str(t+2.5),"B","J",b"K",not acked)[2]
                    else:reply=None
                    seen.append((p,ok,reply))
                    t+=1
                    if reply==b"K":
                        assert arm=="acked"
                        for x in route(p,A,frozenset().union(*(MASK[z] for z in ws[0])))[1:]:
                            assert swept(x);p=x;t+=1
                        break
                assert t<=end and p==A
                with sqlite3.connect(db) as con:
                    assert con.execute("select count(*) from receipt where cut<=?",(cut,)).fetchone()[0]==1
                    if hold:
                        # The held source consumes qualified return to the same shelter,
                        # not absence of another RF packet.
                        con.execute("insert into clearance values('shelter',?)",(t,))
                        con.execute("insert into effect values(?,?)",(w,t,))
                    effect,=con.execute("select cut from effect").fetchone()
                    assert effect<=end
            else:
                with sqlite3.connect(db) as con:assert con.execute("select count(*) from receipt").fetchone()[0]==0
            assert r.send("55","Side","Far",b"G")[2]==b"G"
            return bool(policy),t,tuple(seen)
        finally:r.close()

def check_join():
    from contingent_probe import adaptive
    H=((1,2),(2,3))
    assert adaptive(H,13,20) and held(H,13,20)
    for fn in adaptive,held:
        assert not fn(H,12,43) and not fn(H,22,19)
    assert no_ack(H,22,43) and not no_ack(H,21,43) and not no_ack(H,22,42)
    assert back(W,MASK[2],B).get(V) is None
    assert back(V,MASK[1],B).get(W) is None
    for w,c in H:
        p,et,rows=run_hyp(w,c,True,False,"acked",13,20)
        assert p and len(rows) in (1,2)
        p,et,rows=run_hyp(w,c,False,False,"blind",22,43)
        assert (p,et,rows)==(True,43,((X,True,None),))
        assert run_hyp(w,c,False,False,"blind",13,20)==(False,0,())
        p,et,rows=run_hyp(w,c,False,True,"held",13,20)
        assert p and et==20 and len(rows)==2 and sum(x[1] for x in rows)==1 and all(x[2] is None for x in rows)
    print("8 native exact-once cases: qualified ACK 13/20; silent immediate 22/43; silent held 13/20")
    print("both short inter-contact routes are cut in a live settled alternative")

if __name__=="__main__":check_join()
