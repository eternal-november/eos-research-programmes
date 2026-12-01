"""R5: scoped physical observation preserved across a real effect and grant delivery."""
from visibility_segments import equivalent, any_view, coincidence
from layout_relocation import MAZES,adj,bfs,block,Q
from world import R,xy,intersect
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from radio_io import Radio

K=0
START=(0,0)
GOALS=((1,1),(2,0))
STATIONS=((0,2),(2,1))
MODES=('timely','late','lost','retired')
REVEAL={'timely':1,'late':2}

def options(w,p):
    return (p,*(q for q in adj(K,p) if q!=w))

def restrictions(w,p,scope,sz):
    ds=tuple(bfs(K,p[i],w) for i in range(2))
    if scope:
        ans=[]
        for i in range(2):
            if GOALS[i] not in ds[i] or ds[i][GOALS[i]]>sz:return None
            ans.append(next(x for x in options(w,p[i])
                        if bfs(K,x,w).get(GOALS[i],sz+1)<=sz-1))
        return tuple(ans)
    ans=[]
    for x in product(*(options(w,k) for k in p)):
        if not equivalent(K,w,p[0],x[0],p[1],x[1]):continue
        if all(bfs(K,x[i],w).get(GOALS[i],sz+1)<=sz-1 for i in range(2)):
            ans.append(x)
    return ans

def routes(w,p,n):
    if n==0:
        yield (p,)
        return
    for q in options(w,p):
        for tail in routes(w,q,n-1):
            yield (p,)+tail

def fullcheck(w,p,t,d,reveal):
    # independent route tubes: enumerate terminal state paths and check exact
    # same observed continuous output until authority can be consumed.
    found=set()
    for a,b in product(routes(w,p[0],d-t),routes(w,p[1],d-t)):
        if (a[-1],b[-1])!=GOALS:continue
        durable=True
        for j in range(min(d,reveal)-t):
            if (a[j],a[j+1])==(b[j],b[j+1]):continue
            cross=coincidence(a[j],a[j+1],b[j],b[j+1])
            if any_view(K,w,a[j],a[j+1],omit=cross) or any_view(K,w,b[j],b[j+1],omit=cross):
                durable=False;break
        if durable:found.add((a[1],b[1]))
    return found

def choose(w,d):
    p=(START,START)
    candidates=restrictions(w,p,False,d)
    A=fullcheck(w,p,0,d,1)
    B=fullcheck(w,p,0,d,2)
    assert set(candidates)==A
    # Freeze one first move before any actual notice. Prefer policies which
    # also retain the possibility of meeting the old deadline after late notice.
    return (next(iter(sorted(A&B)),None) or next(iter(sorted(A)),None)),(bool(A),bool(B))

def compile_policy(w,d,first):
    """Off-line synthesis on admitted histories. Outputs only per-target rows."""
    rows={}
    def go(t,p,word):
        if t==d:return
        for recognized in ((False,) if t==0 else ((True,) if word[-1] else (False,True))):
            scope=word+(recognized,)
            if t==0:
                nxt=first or p
            elif recognized:
                nxt=restrictions(w,p,True,d-t) or p
            else:
                r=fullcheck(w,p,t,d,min(t+1,d))
                nxt=next(iter(sorted(r)),None) or p
            assert recognized or equivalent(K,w,p[0],nxt[0],p[1],nxt[1])
            for i,g in enumerate(GOALS):
                rows[g,scope]=p[i],nxt[i]
            go(t+1,nxt,scope)
    go(0,(START,START),())
    return rows

def simulate(w,d,mode,goal,rows):
    radio=Radio(2)
    try:
        with TemporaryDirectory() as tmp,sqlite3.connect(Path(tmp)/'run.db') as db:
            db.executescript("""
                create table scope(epoch integer not null, holder text not null);
                insert into scope values (2, 'O');
                create table pose(x integer not null,y integer not null);
                insert into pose values (0,0);
                create table visit(x integer not null,y integer not null,cut integer not null);
                create table prior(msg blob);
            """)
            diagnostic=radio.send('.125','Side','Far',b'G')[2]
            assert diagnostic==b'G'
            db.execute('insert into prior values (?)',(diagnostic,))
            grant=None; positions=[START]; seen=()
            gain=(2 if mode=='late' else 1)
            for t in range(d):
                if t==gain:
                    grant=radio.send(str(t),'C','J',b'2',mode=='lost')[2]
                    if mode=='retired':
                        db.execute("update scope set epoch=3,holder='other'")
                with db:
                    current,holder=db.execute('select epoch,holder from scope').fetchone()
                    recognized=holder=='O' and grant==str(current).encode('ascii')
                    seen+=(recognized,)
                    previous,dest=rows[goal,seen]
                    assert previous==db.execute('select x,y from pose').fetchone()
                    # Real effect in the declared planar plant; assignment is
                    # not a radio field or input to the observer.
                    assert dest in options(w,previous)
                    assert not block(previous,dest,MAZES[K].boxes,R)
                    db.execute('update pose set x=?,y=?',dest)
                    if (t+1==d) and dest==goal:
                        db.execute('insert into visit values (?,?,?)',(*goal,t+1))
                positions.append(dest)
            earned=db.execute('select cut from visit').fetchone()
            assert db.execute('select msg from prior').fetchall()==[(b'G',)]
            return tuple(positions),earned[0] if earned else None
    finally:radio.close()

def main():
    assert all(bfs(K,START,w)[g]==2 for w,g in product(STATIONS,GOALS))
    outcomes={}
    for w,d in product(STATIONS,(2,3)):
        a,c=choose(w,d)
        rows=compile_policy(w,d,a)
        for mode in MODES:
            runs=tuple(simulate(w,d,mode,h,rows) for h in GOALS)
            reveal=REVEAL.get(mode,d)
            for j in range(min(d,reveal)):
                assert equivalent(K,w,*runs[0][0][j:j+2],*runs[1][0][j:j+2])
            yes=tuple(x[1] for x in runs)
            assert (all(yes)==({'timely':c[0],'late':c[1]}.get(mode,w==STATIONS[0]))), (w,d,mode,yes,c)
            outcomes[w,d,mode]=yes
    for w in STATIONS:
        shape=fullcheck(w,(START,START),0,2,1)
        assert not any(a==b for a,b in shape) # full physical-prefix equality is too strong
    for w,d in product(STATIONS,(2,3)):
        print(w,d,*(outcomes[w,d,m] for m in MODES))
    w,u,v=(0,4),(1,5),(1,6)
    assert v in options(w,u) and not any_view(K,w,u,u) and not any_view(K,w,v,v)
    O=xy(w); P=tuple(a+Q(3,16)*(b-a) for a,b in zip(xy(u),xy(v)))
    assert sum((o-p)**2 for o,p in zip(O,P))<=25
    assert all(intersect(O,P,box) is None for _,box in MAZES[K].boxes)
    assert not equivalent(K,w,u,v,u,u)
    print('endpoint-only equality fails: native layout shows the moving branch at phase 3/16')
    print('32 native broker and exact swept geometric traces: timely, late, lost, and retired role')
if __name__=='__main__':main()
