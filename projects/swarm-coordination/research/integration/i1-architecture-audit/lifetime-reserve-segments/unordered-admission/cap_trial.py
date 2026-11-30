"""Causal native controls for clipping across actual bank resize posts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,subprocess,sys
from capacities import evaluate,simulate
from closure import perms
from radio_io import Radio
from reserve_trial import effect

ROOT=Path(__file__).resolve().parent
w=(2,0,0,-2,-2,2)
markers=(1,2)
edges=((0,1),(1,2),(0,3),(0,4),(3,5),(4,5),(2,5))

def resize(db,i,c,e):
    with sqlite3.connect(db) as s:
        s.execute("begin immediate")
        done={a for (a,) in s.execute("select id from log")}
        assert all(a in done for a,b in e if b==i) and i in markers and i not in done
        s.execute("update bank set q=min(q,?),c=?",(c,c))
        s.execute("insert into log values (?)",(i,))

def run(o,C,x,e):
    with TemporaryDirectory() as t:
        db=Path(t)/"bank"
        with sqlite3.connect(db) as s:
            s.executescript("create table bank(q int,c int);create table log(id int primary key);")
            s.execute("insert into bank values (?,?)",(x,C[0]))
        r=Radio(6);paid=0; refused=False
        try:
            for t,i in enumerate(o,1):
                if refused:break
                if i in markers:
                    subprocess.run([sys.executable,"-B",str(ROOT/"cap_trial.py"),str(db),
                         str(i),str(C[markers.index(i)+1]),repr(e)],check=True)
                    continue
                with sqlite3.connect(db) as s:
                    s.execute("begin immediate")
                    q,c=s.execute("select q,c from bank").fetchone()
                    seen={a for (a,) in s.execute("select id from log")}
                    assert all(a in seen for a,b in e if b==i)
                    if i in (0,5):
                        delta=effect();assert delta==2
                    else:
                        if q<2:
                            refused=True
                            continue
                        data=b"rA" if i==3 else b"rB"
                        ack=r.send(str(t/8),"A" if i==3 else "B","J",data,i==3)
                        assert ack[:3]==((1,0,None) if i==3 else (1,1,data))
                        delta=-len(data);paid+=1
                    s.execute("update bank set q=min(c,q+?)",(delta,))
                    s.execute("insert into log values (?)",(i,))
            assert r.send("0.875","Side","Far",b"G")[:3]==(1,1,b"G")
            with sqlite3.connect(db) as s:q,c=s.execute("select q,c from bank").fetchone()
            if not refused:assert paid==2 and c==C[-1]
            return None if refused else q
        finally:r.close()

def main():
    count=0
    for e in (edges,edges+((3,1),)):
        orders=list(perms(len(w),e))
        for caps in ((4,4,4),(4,3,4)):
            vals=[]
            for o in orders:
                q=run(o,caps,2,e)
                assert q==simulate(w,o,markers,caps,2)
                vals.append(q);count+=1
            q,failure=evaluate(w,e,markers,caps,2)
            assert q==(None if None in vals else min(vals))
            if failure is not None:
                assert run(failure,caps,2,e) is None
                count+=1
            if caps==(4,3,4):
                assert (q is not None)==((3,1) in e)
    print(count,"native charge and resize paths; re-expansion does not restore clipped reserve")
    print("qualifying one departure before the independently owned shrink protects both attempts")
if __name__=="__main__":
    if len(sys.argv)>1:
        import ast
        path,j,k,source=sys.argv[1:]
        resize(path,int(j),int(k),ast.literal_eval(source))
    else:main()
