from uniform_contact import *

def adaptive(hyps,cut=DEADLINE,end=HOLD):
    """Full common-information search; a missing ACK implies no panel only in this fixture."""
    @cache
    def ret(ws):
        return back(A,frozenset().union(*(MASK[w] for w in ws)),B)
    @cache
    def walk(p,t,H):
        if t>=cut:return None
        if p in GEOM:
            yes=tuple((w,c) for w,c in H if p not in LOSSES[c])
            no=tuple((w,c) for w,c in H if p in LOSSES[c])
            ws=tuple(sorted(set(w for w,c in yes)))
            # Never attempt a binding send with an admitted unsafe successor.
            if yes and t+1+ret(ws).get(p,10**5)<=end:
                tail=walk(p,t+1,no) if no else ()
                if tail is not None:
                    return (("send",p,t,ws),)+tail
        for q in (*base[p],p):
            if q==B:continue
            suf=walk(q,t+1,H)
            if suf is not None:return (("move",q,t,None),)+suf
        return None
    return walk(A,0,hyps)

FULL=frozenset(product(BOTH,range(2,5)))
NARROW=FULL-{(1,3)}
RULES=(NARROW,FULL)

def play(world,changed,word,code,deliver,cut=DEADLINE,end=HOLD,rule=1):
    """Separate source capture, link publication, controller and custody writer."""
    r=Radio(1)
    with TemporaryDirectory() as temp:
        db=Path(temp)/"authority.sqlite"
        try:
            with sqlite3.connect(db) as con:
                con.executescript("""
                    create table captured(word integer primary key, epoch integer check(epoch=1));
                    create table pinned(world integer check(world between 0 and 2));
                    create table allowed(rule integer, mode integer, scope integer, primary key(rule,mode,scope));
                    create table newlink(scope integer check(scope between 2 and 4), epoch integer check(epoch=2), rule integer not null);
                    create trigger admits before insert on newlink when not exists
                      (select 1 from allowed join pinned on mode=world where rule=new.rule and scope=new.scope)
                      begin select raise(abort,'inadmissible joint source history');end;
                    create table settlement(report text primary key, site text, ack integer check(ack=1));
                    create table plant(panel integer not null); insert into plant values(-1);
                    create trigger capture_once before update on captured begin
                      select raise(abort,'sealed capture');end;
                    create trigger after_capture before insert on newlink when
                      not exists(select * from captured) begin select raise(abort,'uncaptured');end;
                    create trigger bind_panel before update on plant
                      when old.panel!=-1 or not exists(select * from settlement)
                      begin select raise(abort,'no binding ack');end;""")
                con.execute("insert into pinned values(?)",(world,))
                con.executemany("insert into allowed values(?,?,?)",((i,w,c) for i,S in enumerate(RULES) for w,c in S))
                con.execute("insert into captured values(?,1)",(word,))
            prior=r.send(".25","A","J",bytes([word]))
            assert prior[:3]==(1,1,bytes([word]))
            with sqlite3.connect(db) as con:
                con.execute("insert into newlink values(?,2,?)",(changed,rule))
                now,law=con.execute("select scope,rule from newlink where epoch=2").fetchone()
                new=4*law+(now-2)
            link=r.send("2","C","J",bytes([new]),not deliver)[2]
            W=code[prior[2][0]]
            if link is not None:
                i,s=divmod(link[0],4)
                keys=tuple(sorted((w,c) for w,c in RULES[i] if w in W and c==s+2))
            else:
                keys=tuple(sorted((w,c) for w,c in FULL if w in W))
            assert (world,changed) in keys
            plan=adaptive(keys,cut,end)
            q=A;t=0; attempts=[];result=None
            if plan is not None:
                for cmd,p,now,ws in plan:
                    assert now==t
                    if cmd=="move":
                        assert p==q or p in base[q] and not block(q,p,walls,R)
                        q=p;t+=1;continue
                    assert p==q and p in GEOM
                    attempts.append((q,t))
                    receipt=r.send(str(t+3.25),"J","B",b"Q",q in LOSSES[changed])[2]
                    if receipt is not None:
                        # Confirmation plus the bound serial effect; controller does not read panel.
                        assert t+1<=cut and receipt==b"Q"
                        assert r.send(str(t+3.5),"B","J",b"K")[2]==b"K"
                        with sqlite3.connect(db) as con:
                            con.execute("insert into settlement values('Q',?,1)",(str(p),))
                            con.execute("update plant set panel=?",(world,))
                        seq=route(q,A,frozenset().union(*(MASK[w] for w in ws)))
                        assert all(not block(a,b,walls+(panel(P[world]),),R) for a,b in zip(seq,seq[1:]))
                        assert t+len(seq)<=end
                        result=(q,t+len(seq));break
                    else:
                        with sqlite3.connect(db) as con:
                            assert con.execute("select count(*) from settlement").fetchone()==(0,)
                            assert con.execute("select panel from plant").fetchone()==(-1,)
                    t+=1
                assert result is not None
            assert r.send(str(end+10),"Side","Far",b"G")[:3]==(1,1,b"G")
            return result,tuple(attempts)
        finally:r.close()

def main():
    count=0
    for c in range(1,5):
        for size in range(1,4):
            for W in combinations(BOTH,size):
                for d,h in product(range(6,24),range(12,46,3)):
                    assert bool(adaptive(tuple(product(W,(c,))),d,h))==bool(choose(W,LOSSES[c],d,h))
                    count+=1
    for W in ((0,),(1,),(2,),(0,1),(1,2),(0,2),BOTH):
        keys=tuple(product(W,range(2,5)))
        if W==(0,):assert adaptive(keys) is not None
        else:assert adaptive(keys) is None
    h0=tuple(product((0,),range(2,5)))
    assert adaptive(h0,13,20) and not adaptive(h0,12,43) and not adaptive(h0,22,19)
    for w in (1,2):
        keys=tuple(product((w,),range(2,5)))
        assert not adaptive(keys,36,75)
        assert not adaptive(keys,37,57)
        assert adaptive(keys,37,58)
    tries=[]
    for w,c,heard in product(BOTH,range(2,5),(False,True)):
        v,trace=play(w,c,w,{0:(0,),1:(1,),2:(2,)},heard)
        assert bool(v)==(heard or w==0)
        if trace:tries.append(len(trace))
    assert max(tries)==2
    codes={0:(0,1),1:(2,)}
    assert {x for x,_ in NARROW}=={x for x,_ in FULL}
    assert {y for _,y in NARROW}=={y for _,y in FULL}
    for w,c in sorted(NARROW):
        result,_=play(w,c,int(w==2),codes,True,rule=0)
        assert result is not None
    try:play(1,3,0,codes,True,rule=0)
    except sqlite3.IntegrityError as e:assert str(e)=="inadmissible joint source history"
    else:raise AssertionError("inadmissible source combination was published")
    for w,c in sorted(FULL):
        result,_=play(w,c,int(w==2),codes,True,rule=1)
        assert bool(result)==(c!=3 or w==2)
    print("17 native capture-preserving join cases with same marginals, plus actual source rejection")
    print(count,"extra exhaustive known-scope comparisons including arbitrary retries")
    print("18 native after-capture scope deliveries/losses, up to two actual attempts")
    print("without scope notice: mode 0 still covers at 22/43; modes 1,2 need 37/58")

if __name__=="__main__":main()
