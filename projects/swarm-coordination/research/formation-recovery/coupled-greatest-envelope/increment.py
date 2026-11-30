"""A real late named waypoint can update two owners' longest feasible plans."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sqlite3,sys
from envelope import ROOT,largest,release,at
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H/'source'))
from radio_io import Radio

def from_node(z,V,arcs):
    d={a:None for a in V};d[z]=F(0)
    for _ in V:
        changed=False
        for x,y,w in arcs:
            if d[x] is not None and (d[y] is None or d[y]>d[x]+w):
                d[y]=d[x]+w;changed=True
        if not changed:return d
    return None

def one(V,edges,old,a,b,w):
    rev=from_node(b,V,edges)
    assert rev is not None
    if rev[a] is not None and rev[a]+w<0:return None
    return {v:old[v] if rev[v] is None else min(old[v],old[a]+w+rev[v]) for v in V}

def graph(knots,spacing,start=(1,3),end=(3,5)):
    V={ROOT}|{(j,k) for j in range(len(knots)) for k in range(2)}
    edges=[]
    def pin(v,x):edges.extend([(ROOT,v,x),(v,ROOT,-x)])
    for j,t in enumerate(knots):
        edges.append(((j,1),(j,0),-spacing))
        if j==0 or j==len(knots)-1:
            for k in (0,1):pin((j,k),(start if j==0 else end)[k])
        if j:
            dt=t-knots[j-1]
            for k in (0,1):
                edges.extend([((j,k),(j-1,k),dt),((j-1,k),(j,k),dt)])
    return V,edges

def appointment(p,hold,bound):
    with sqlite3.connect(p) as c:
        c.execute("begin immediate")
        c.execute("update law set epoch=epoch+1,require=?,loose=?",(hold,bound))

def run(hold,heard,narrow,due,direct):
    rf=Radio(4);p=subprocess.Popen([H/'rail'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    events=[]
    def act(*cmd):
        print(*cmd,file=p.stdin,flush=True);ans=p.stdout.readline().strip()
        events.append((tuple(cmd),ans));return ans
    def move(t,a,b):
        rr=act('p',*map(float,(t,a,b)))
        assert tuple(map(float,rr.split()))==tuple(map(float,(t,a,b)))
    try:
        ks=tuple(F(j,4) for j in range(4,17));V,e=graph(ks,2)
        prev=largest(V,e);assert prev
        assert rf.send('.125','A','Far',b'OLD')[:3]==(1,1,b'OLD')
        move(1,1,3)
        with TemporaryDirectory() as td:
            pth=Path(td)/'duty'
            with sqlite3.connect(pth) as c:
                c.executescript("create table law(epoch int,require int,loose int);insert into law values(0,0,0);"
                                "create table actual(time text);")
            subprocess.run([sys.executable,'-B',__file__,str(pth),str(int(hold)),str(int(narrow))],check=True)
            note=rf.send('1.0625','P','B',b'H' if hold else b'O',not heard)
            keep=note[2] in (None,b'H')
            edge=(ROOT,(ks.index(F(2)),1),F(3))
            if keep:
                now=largest(V,e+[edge]) if direct else one(V,e,prev,*edge)
            else:now=prev
            assert now
            seq=[(t,now[j,0],now[j,1]) for j,t in enumerate(ks)]
            threshold=F(5 if narrow else 6)
            target=release(seq,threshold);assert target
            if keep:
                assert at(seq,F(3,2))==(F(3,2),F(7,2))  # can be safe NOW
                assert at(seq,F(2))==(1,3)               # but old stop forces fallback
            executed=None
            for t in sorted(set(ks[1:])|{target}):
                x,y=at(seq,t);move(t,x,y)
                if hold and t==2:assert y==3
                if t==target and t<=due:
                    with sqlite3.connect(pth) as c:
                        epoch,old,cap=c.execute("select * from law").fetchone()
                        assert (epoch,old,cap)==(1,int(hold),int(narrow))
                        assert x+y>=threshold
                        assert act('l',float(threshold))=='held'
                        c.execute("insert into actual values(?)",(str(t),))
                        executed=t
            assert at(seq,F(4))==(3,5)
            assert rf.send('4.125','Side','Far',b'G')[:3]==(1,1,b'G')
            return target,executed,tuple(rf.tape),tuple(events)
    finally:
        p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close();rf.close()

def main():
    checks=0
    ks=tuple(F(j,2) for j in range(2,9))
    for ds,j,a,b,c in product((1,2),range(len(ks)),range(2),range(len(ks)),range(-6,7)):
        V,e=graph(ks,ds);old=largest(V,e);assert old
        edge=((j,a),(b,1-a),F(c,2))
        assert one(V,e,old,*edge)==largest(V,e+[edge]);checks+=1
    count=0
    for hold,heard,cap,deadline in product((0,1),(0,1),(0,1),(F(2),F(3))):
        a=run(hold,heard,cap,deadline,False);b=run(hold,heard,cap,deadline,True)
        assert a==b
        assert a[0]==F(2)-F(cap,2)+int(hold or not heard)
        count+=2
    print(checks,'old-constraint insertions match full exact recomputation')
    print(count,'native time/appointment tests; physically safe current sample can still overpromise the later suffix')
    print('a late front-car appointment tightens both trajectories through actual spacing')
if __name__=='__main__':
    if len(sys.argv)>1:appointment(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
    else:main()
