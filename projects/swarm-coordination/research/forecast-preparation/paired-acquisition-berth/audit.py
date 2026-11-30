"""Two support laws with identical lawful unpaired data, distinct joint risks."""
from collections import deque
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing
import subprocess,sqlite3
from world import nodes,base,edge,mask,panel,block,ray,walls,R,xy,distances
P0=((0,0),(0,1))
P1=((0,2),(0,3))
PANELS=(P0,P1)
S=(1,1)
G=((2,2),(1,2))
T=7
COST=Q(1,4)
H=Path(__file__).resolve().parent

def observe(z,i,scene):
    a,b=map(xy,PANELS[i]);target=tuple((x+y)/2 for x,y in zip(a,b))
    if sum((p-q)**2 for p,q in zip(xy(z),target))>Q(25,16):return None
    hit=ray(z,target,scene)[1]
    # At the permitted views a clear ray is usable negative evidence;
    # we do not equate an obstructed or out-of-range read with open.
    assert hit is None or hit==panel(PANELS[i])[0]
    return int(hit is not None)

def visibility(z):
    return sum(1<<i for i in range(2) if observe(z,i,walls) is not None)

def shortest(goal,want,remove):
    """Exhaustive synchronized search over center and attained measurement set."""
    start=(S,visibility(S));p={start:None};todo=deque(p)
    while todo:
        s=todo.popleft()
        u,seen=s
        if u==goal and seen&want==want:
            path=[]
            while s is not None:path.append(s[0]);s=p[s]
            return tuple(path[::-1])
        for v in sorted(base[u]):
            if edge(u,v) in remove:continue
            t=(v,seen|visibility(v))
            if t not in p:p[t]=s;todo.append(t)
    return None

def distance_proof():
    for i,e in enumerate(PANELS):
        assert mask(e)=={e}
        assert {z for z in nodes if observe(z,i,walls) is not None}==set(e)
        for z,bits in product(nodes,product(range(2),repeat=2)):
            scene=walls+tuple(panel(q) for q,f in zip(PANELS,bits) if f)
            assert observe(z,i,scene)==(bits[i] if z in e else None)
    d=[]
    for i,g in enumerate(G):
        base_bound=len(shortest(g,3,()))-1
        upper=len(shortest(g,3,PANELS))-1
        reference=lambda cut:min(distances(x,cut)[S]+distances(y,cut)[x]+distances(g,cut)[y]
                                  for L,U in ((P0,P1),(P1,P0)) for x,y in product(L,U))
        assert base_bound==reference(())==upper==reference(PANELS)==(8,7)[i]
        assert all(len(shortest(g,j,PANELS))-1<=T for j in (0,1,2))
        assert len(shortest(g,0,PANELS))-1==(2,3)[i]
        d.append((base_bound,upper))
    print("open-map lower bounds and both-closed witness lengths",d)

def bayes_data(p):
    # q=P(equal). Local observations are fair for all q.
    return {(0,0):p/2,(1,1):p/2,(0,1):(1-p)/2,(1,0):(1-p)/2}

def projection(law,which):
    out={}
    for b,w in law.items():out[b[which]]=out.get(b[which],0)+w
    return out

def identification():
    for i in (0,1):assert projection(bayes_data(0*Q(1)),i)==projection(bayes_data(Q(1)),i)=={0:Q(1,2),1:Q(1,2)}
    def regret(q,a):return a*COST+(1-a)*q/2-min(COST,q/2)
    rate=1-2*COST
    assert rate==Q(1,2) and regret(0,rate)==regret(1,rate)==Q(1,8)
    for k in range(65):
        a=Q(k,64)
        assert max(regret(0,a),regret(1,a))>=Q(1,8)
        q=a
        assert bayes_data(q)[1,1]==q/2
    assert regret(0,0)==regret(1,1)==0
    print("fixed unpaired law cannot identify risk; sharp [0,1/2], minimax regret 1/8")

class Pipe:
    def __init__(self):
        self.p=subprocess.Popen([str(H/"native"),"5"],cwd=H,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def send(self,t,a,b,data):
        print(t,a,b,data.hex(),0,file=self.p.stdin,flush=True)
        x,y,z,u,v=self.p.stdout.readline().split()
        return int(x),int(y),None if z=="-" else bytes.fromhex(z),int(u),int(v)
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=4)==0;self.p.stdout.close()

def replay(bits,goal,want,wrong_grant=False,calibration=None):
    ray_set={i for i in range(2) if want & 1<<i}
    path=shortest(G[goal],want,PANELS)
    if len(path)-1>T:
        assert goal==0 and want==3
        return None
    scene=walls+tuple(panel(e) for i,e in enumerate(PANELS) if bits[i])
    assert path[0]==S and path[-1]==G[goal]
    radio=Pipe()
    try:
        with TemporaryDirectory() as d,closing(sqlite3.connect(Path(d)/"pledge.db")) as a,closing(sqlite3.connect(Path(d)/"samples.db")) as r:
            a.execute("CREATE TABLE meeting(epoch PRIMARY KEY, berth)")
            a.execute("INSERT INTO meeting VALUES(1,?)",(goal,));a.commit()
            r.execute("CREATE TABLE samples(mission,site,cut,bit,PRIMARY KEY(mission,site))")
            for k,p in enumerate(path):
                if k:assert p in base[path[k-1]] and not block(path[k-1],p,scene,R)
                for i in ray_set:
                    x=observe(p,i,scene)
                    if x is not None:r.execute("INSERT OR IGNORE INTO samples VALUES('named run',?,?,?)",(i,k,x))
            r.commit()
            observed=tuple(r.execute("SELECT site,bit FROM samples WHERE mission='named run' ORDER BY site"))
            assert observed==tuple((i,bits[i]) for i in sorted(ray_set))
            if wrong_grant:
                a.execute("INSERT INTO meeting VALUES(2,?)",(1-goal,));a.commit()
            current=a.execute("SELECT berth FROM meeting ORDER BY epoch DESC LIMIT 1").fetchone()[0]
            assert radio.send("7.0625","Side","Base",b"DIAG")==(1,1,b"DIAG",4,4)
            if current!=goal:
                # Physical arrival does not prove authority to use this
                # berth for the old maintenance job or the calibration.
                assert wrong_grant
                return "wrong berth"
            assert radio.send("7.125","B","Far",b"MAINT")==(1,1,b"MAINT",5,5)
            if not observed:return ()
            # Two binary values fit in one byte; the code has a
            # separately agreed observation mask for each legal plan.
            packed=bytes((sum(x<<i for i,x in observed),))
            if calibration is not None:return calibration(radio,observed,packed)
            got=radio.send("7.25","A","Base",packed)
            assert got==(1,1,packed,1,5)
            return observed
    finally:radio.close()

def main():
    distance_proof();identification()
    count=0
    for bits,g,want in product(product(range(2),repeat=2),(0,1),range(4)):
        r=replay(bits,g,want);count+=r is not None
        assert (r is None)==(g==0 and want==3)
    assert all(replay(b,1,3,True)=="wrong berth" for b in product(range(2),repeat=2))
    print(count,"admissible native worlds; 4 late wrong-berth controls preserve the independent diagnostic")
if __name__=="__main__":main()
