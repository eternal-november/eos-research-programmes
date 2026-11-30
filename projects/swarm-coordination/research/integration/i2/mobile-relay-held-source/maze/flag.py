"""A geometry-derived physical cue can change the route it authorizes."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from itertools import product
import sqlite3,sys
from bound_cue import A,B,P,COMMON,V,PANELS,MODES,D,install,path,choose
from bifurcation import back
from radio_io import Radio
import world as w
from world import Q,xy,E,R,block,intersect,walls

HERE=Path(__file__).resolve().parent
def centre(j):
    q=((3,0),(1,0))[j]
    return tuple((u+v)/2 for u,v in zip(xy(P),xy(q)))
def object_box(j):
    x,y=centre(j);eps=Q(1,20)
    return (x-eps,x+eps,y-eps,y+eps)
def emitted(db,cmd,j):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        c.execute("update marker set type=?,point=?,generation=generation+1",(cmd,int(j)))

def read(db):
    with sqlite3.connect(db) as c:return c.execute("select * from marker").fetchone()

def report(db):
    mount,m,n=read(db)
    if mount not in ("ground","raised"):return None
    shape=("tag-"+str(n),object_box(m))
    wallset=walls
    if mount=="raised":
        # The supplied fixed boxes are filtered at the declared reading
        # height, without changing the separately scored vehicle slice.
        old=w.Z
        try:w.Z=Q(3,4);wallset=w.load()
        finally:w.Z=old
    aim=xy(P)
    yes=[]
    for j in (0,1):
        seen=[(hit,tag) for tag,b in wallset+(shape,) if (hit:=intersect(aim,centre(j),b)) is not None]
        if seen and min(seen)[1]==shape[0]:yes.append(j)
    assert len(yes)<=1
    return yes[0] if yes else None

def erosion(m,form):
    if form!="ground":return frozenset()
    b=object_box(m)
    return frozenset((p,q) for p,q in E if block(p,q,(("flag",b),),R))

def shortest_finish(mode,before,clock,direct):
    after=before|MODES[mode]
    if direct:
        active={P};sol=[]
        for t in range(clock,D):
            for p in sorted(active&set(V)):
                starts={p};q=t+1
                while A not in starts and q<33:
                    starts|={j for i in tuple(starts) for j in w.base[i] if j!=B and w.edge(i,j) not in after}
                    q+=1
                if A in starts:sol.append((q,t,p))
            active|={j for i in tuple(active) for j in w.base[i] if j!=B and w.edge(i,j) not in before}
        return min(sol,default=None)
    left=back(P,before,B);right=back(A,after,B)
    return min(((clock+left[p]+1+right[p],clock+left[p],p) for p in V if p in left and p in right
        and clock+left[p]+1<=D and clock+left[p]+1+right[p]<=33),default=None)

def run(which,hardware,remove,direct):
    rf=Radio(1)
    with TemporaryDirectory() as td:
        db=Path(td)/"actuator"
        with sqlite3.connect(db) as c:
            c.executescript("create table marker(type text,point int,generation int);insert into marker values('off',0,0);"
               "create table wall(which int,epoch int,leased int,final int);create table ack(msg text primary key);")
            c.execute("insert into wall values (?,1,0,0)",(which,))
        cli=[sys.executable,"-B",str(HERE/"flag.py"),str(db)]
        try:
            assert rf.send(".125","A","J",b"Q")[:3]==(1,1,b"Q")
            assert rf.send("1.25","P","J",b"H")[:3]==(1,1,b"H")
            assert rf.send("3","C","Far",b"X")[:3]==(1,1,b"X")
            assert rf.send("3.5","C","J",b"R")[2] is None # same oldest sender
            paid=list(COMMON); clock=2; adm=hardware
            assert all(not block(a,b,walls,R) for a,b in zip(paid,paid[1:]))
            first=erosion(which,hardware)
            d=back(A,first,B)
            # The provider may not introduce an obstruction that destroys
            # the pilot's old protected return without a qualified removal.
            if P not in d or d[P]+clock>33:
                if not remove:adm="off"
            check_output([*cli,adm,str(which)])
            received=report(db)
            scene=erosion(which,adm)
            plan=shortest_finish(received,scene,clock,direct) if received is not None else None
            if adm=="raised":assert plan==choose(P,2,33,(MODES[received],),direct)
            if adm=="ground" and remove and not plan:
                check_output([*cli,"off",str(which)]) # actual opener now relinquishes ground intrusion
                clock+=1;scene=frozenset()
                plan=shortest_finish(received,scene,clock,direct)
            if plan:
                full,t,p=plan
                with sqlite3.connect(db) as c:c.execute("update wall set leased=1")
                prefix=path(P,p,scene)
                assert len(prefix)-1+clock==t
                assert rf.send(str(t+1.625),"J","B",b"Q")[:3]==(1,1,b"Q")
                assert rf.send(str(t+2.625),"B","J",b"K")[:3]==(1,1,b"K")
                with sqlite3.connect(db) as c:c.execute("insert into ack values('Q')")
                affected=install(db)
                assert affected==received
                tail=path(p,A,scene|MODES[affected])
                assert t+len(tail)==full<=33
                result=full
            else:
                route=path(P,A,scene)
                assert clock+len(route)-1<=33
                result=0
            assert rf.send("38","Side","Far",b"G")[:3]==(1,1,b"G")
            return adm,received,result,tuple(rf.tape)
        finally:rf.close()

def main():
    n=0
    for k,m,b in product(range(2),("raised","ground","off"),range(2)):
        a=run(k,m,b,False);assert a==run(k,m,b,True);n+=2
        assert bool(a[2])==bool(m=="raised" or m=="ground" and b and k==1)
        if m=="ground" and not b and k==1:assert a[0]=="off"
    print(n,"native replacement traces; physical ray delivers the source choice without a cue byte")
    print("lowered marker may block the route it certifies or even the old return; raised marker is separate hardware")
    print("lawful one-cut removal restores only the alternate with spare time")
if __name__=="__main__":
    if len(sys.argv)>1:emitted(*sys.argv[1:])
    else:main()
