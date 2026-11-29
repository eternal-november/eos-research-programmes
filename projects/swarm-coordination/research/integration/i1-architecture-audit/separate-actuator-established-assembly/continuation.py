from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from itertools import product
from contextlib import redirect_stdout
import json,sys,sqlite3
ROOT=Path(sys.argv[1]).resolve()
SRC=ROOT/"history"

def call(p,cmd,*args):
    return json.loads(check_output([sys.executable,"-B",str(SRC/"plant.py"),
                                   str(p),cmd,*map(str,args)],text=True))

def scenario(p,m):
    assert call(p,"start")=="ready"
    old=[]
    for t,a in enumerate((1,1,-1,-1)):
        if t in (1,2):assert call(p,"replace",t,3)=="replaced"
        y=call(p,"apply",t,min(t,2),a,int(t in m),"direct")
        old.append(y)
    assert call(p,"observe")==[4,2,0,0] and old[-1]==[0,0,4,4]
    S,E=call(p,"evaluate")
    return [old[0],S,E]

def data(p):
    with sqlite3.connect(p) as db:
        # Copy actual source state and retained effects to independent
        # modeled fork. Later allowed operations never query this table.
        return db.serialize()

def restore(bytes,p):
    with sqlite3.connect(":memory:") as cache,sqlite3.connect(p) as db:
        cache.deserialize(bytes);cache.backup(db)

def trajectory(p,commands):
    out=[]
    assert call(p,"replace",3,3)=="replaced"
    for t,(a,e) in enumerate(commands,4):
        out.append(call(p,"observe"))
        out.append(call(p,"apply",t,3,a,e,"direct"))
    out.append(call(p,"observe"))
    return out

def main():
    with TemporaryDirectory() as u:
        src=Path(u)
        A,B=(src/"A",src/"B")
        oldA,sA,eA=scenario(A,{0,2});oldB,sB,eB=scenario(B,{1,3})
        assert sA==sB and eA!=eB and oldA!=oldB
        a,b=data(A),data(B)
        c=0
        for sched in product(tuple(product((-1,0,1),(0,1))),repeat=2):
            P,Q=src/f"p{c}",src/f"q{c}"
            restore(a,P);restore(b,Q)
            assert trajectory(P,sched)==trajectory(Q,sched)
            c+=1
        print(c,"paired native continuation interleavings agree despite different actual earlier result")
        print("No future observation of this state can recreate that reply absent a historical source")
if __name__=="__main__":main()
