from active_retry_observer_probe import *
HYP=((1,2),(2,3))

def synth(scancost,cut,end,delays,slots=None,erasure=False,first=None):
    # World state includes actual accepted custody time. Absence of a hit
    # depends on optical access and on whether effect has executed yet.
    def active(row,t):
        w,c,d,rc=row
        return rc>=0 and rc+d<=t
    @cache
    def clean_route(src,t,H):
        if t>end:return None
        if src==A:return ()
        opts=[]
        for q in base[src]:
            if q==B or any(active(r,t) and edge(src,q) in MASK[r[0]] for r in H):continue
            tail=clean_route(q,t+1,H)
            if tail is not None:opts.append((("move",q,t),)+tail)
        return min(opts,key=len,default=None)
    @cache
    def go(p,t,S,k,started):
        if all(r[-1]>=0 for r in S):
            v=clean_route(p,t,S)
            if v is not None:return v
        if t>=cut:return None
        if k and t+scancost<cut and (slots is None or t in slots):
            for i in (1,2):
                obs={}
                for r in S:
                    a=optical(p,i,r[0] if active(r,t) else None)
                    obs.setdefault(a,[]).append(r)
                if len(obs)<2:continue
                if erasure:obs[None]=S
                routes=[]
                for o,a in obs.items():
                    sub=go(p,t+scancost,tuple(a),k-1,started)
                    if sub is None:break
                    routes.append((o,sub))
                else:return (("scan",p,t,i,tuple(routes)),)
        if p in GEOM and (first is None or p in first or started):
            T=tuple((w,c,d,t+1 if rc<0 and p not in LOSSES[c] else rc) for w,c,d,rc in S)
            if T!=S:
                tail=go(p,t+1,T,k,True)
                if tail is not None:return (("send",p,t),)+tail
        for q in (*base[p],p):
            if q==B or any(active(r,t) and edge(p,q) in MASK[r[0]] for r in S):continue
            tail=go(q,t+1,S,k,started)
            if tail is not None:return (("move",q,t),)+tail
        return None
    return go(A,0,tuple((w,c,d,-1) for w,c in HYP for d in delays),1,False)

def execute(plan,w,ctx,delay,cut,end,cost,reserved=None,erase=False):
    r=Radio(1);p=A;t=0;panel_on=False;scan_events=[];attempts=[]
    with TemporaryDirectory() as tmp:
        db=Path(tmp)/"port.sqlite"
        try:
            with sqlite3.connect(db) as con:
                con.executescript("""
                create table evidence(report text primary key, time integer not null);
                create table installed(time integer not null);
                create table imager(cut integer primary key, user text not null);
                create table source(delay integer not null);
                create trigger timed_effect before insert on installed
                when exists (select 1 from installed)
                or not exists (select 1 from evidence,source where report='Q' and evidence.time+delay=new.time)
                begin select raise(abort,'not the scheduled receipt effect');end;""")
                con.execute("insert into source values(?)",(delay,))
                if reserved is not None:
                    con.execute("insert into imager values(?,?)",(reserved,"diagnostic"))
                try:con.execute("insert into installed values(0)")
                except sqlite3.IntegrityError:pass
                else:raise AssertionError("effect without receipt")
            assert r.send(".125","A","J",b"Q")[2]==b"Q"
            tail=plan or ()
            while tail:
                act,*rest=tail
                name,q,now,*args=act
                assert now==t
                with sqlite3.connect(db) as con:
                    rows=con.execute("select evidence.time+delay from evidence,source").fetchall()
                    if rows and rows[0][0]<=t and not panel_on:
                        con.execute("insert into installed values(?)",(rows[0][0],));panel_on=True
                if name=="scan":
                    assert p==q and t!=reserved and len(args)==2
                    target,bs=args
                    with sqlite3.connect(db) as con:con.execute("insert into imager values(?,'scout')",(t,))
                    observed=None if erase else optical(p,target,w if panel_on else None)
                    scan_events.append((t,p,observed))
                    tail=dict(bs)[observed];t+=cost;continue
                if name=="move":
                    assert p==q or q in base[p] and not block(p,q,walls+((panel(P[w]),) if panel_on else ()),R)
                    p=q
                else:
                    assert name=="send" and p==q and p in GEOM
                    delivered=r.send(str(t+2.25),"J","B",b"Q",p in LOSSES[ctx])[2]==b"Q"
                    if delivered:
                        with sqlite3.connect(db) as con:
                            con.execute("insert or ignore into evidence values('Q',?)",(t+1,))
                        assert r.send(str(t+2.5),"B","J",b"K",True)[2] is None
                    attempts.append((q,t,delivered))
                t+=1;tail=tuple(rest)
            with sqlite3.connect(db) as con:
                q=con.execute("select time from evidence").fetchone()
                assert bool(q)==bool(plan)
                if plan:
                    assert p==A and q[0]<=cut and t<=end
                    dt=q[0]+delay
                    if not panel_on:con.execute("insert into installed values(?)",(dt,))
                    assert con.execute("select time from installed").fetchall()==[(dt,)]
                if reserved is not None:
                    assert con.execute("select user from imager where cut=?",(reserved,)).fetchone()==("diagnostic",)
            # Independent carried diagnostic remains a separate actual radio delivery.
            assert r.send("55","Side","Far",b"G")[2]==b"G"
            return q[0] if q else None,t,tuple(attempts),tuple(scan_events)
        finally:r.close()

def check():
    h=tuple(range(4))
    pos={}
    for d in range(5):
        plan=synth(0,13,20,tuple(range(d+1)))
        assert bool(plan)==(d<=3)
        if plan:
            sends=[(p,t) for cmd,p,t,*_ in plan if cmd=="send"]
            reads=[(p,t) for cmd,p,t,*_ in plan if cmd=="scan"]
            pos[d]=(sends[0],reads[0])
    assert pos=={0:((V,7),(U,9)),1:((V,7),(U,9)),2:((V,7),((1,2),10)),3:((W,7),(U,11))}
    assert not synth(0,13,20,h,slots=tuple(i for i in range(13) if i!=11))
    assert not synth(0,13,20,h,erasure=True)
    assert not synth(0,13,20,h,first={V})
    assert synth(0,13,20,h,first={W})
    assert not synth(1,13,21,(0,)) and not synth(1,14,20,(0,))
    assert synth(1,14,21,(0,))
    assert synth(0,22,43,h,erasure=True)
    n=0
    for D in range(5):
        ds=tuple(range(D+1))
        for w,c in HYP:
            for d in ds:
                val=execute(synth(0,13,20,ds),w,c,d,13,20,0)
                assert bool(val[0])==(D<4)
                n+=1
    for w,c in HYP:
        for d in h:
            assert execute(synth(0,13,20,h,slots=tuple(i for i in range(13) if i!=11)),w,c,d,13,20,0,11)[0] is None
            assert execute(synth(0,13,20,h,erasure=True),w,c,d,13,20,0,erase=True)[0] is None
            assert execute(synth(0,22,43,h,erasure=True),w,c,d,22,43,0,erase=True)[0]==22
            n+=3
        assert execute(synth(1,14,21,(0,)),w,c,0,14,21,1)[0] is not None
        n+=1
    assert n==56
    print("56 native trials, immediate or source-bounded panel progress, actual ray and lost ACK")
    print("selected qualified read cut 9, 10, or 11; at bound three the first contact has to switch")
    print("one exclusive sensing cut needs 14/21; losing the qualified cut or allowing erasure defeats 13/20")

if __name__=="__main__":check()
