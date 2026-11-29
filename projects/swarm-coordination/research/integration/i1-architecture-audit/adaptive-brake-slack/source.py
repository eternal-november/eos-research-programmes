"""Read actual local post-effects from the separately owned simulated actuator."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys
from pilot import policy,step

ROOT=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(ROOT))
from coordinator import plant,open_db
from contextlib import closing

def native(root,lost,arm):
    p=root/"main";log=root/"journal";aux=root/"other"
    assert plant(p,"start")==plant(aux,"start","side")=="ready"
    obs=plant(p,"observe")
    x=tuple(obs[2:])+(0,) # Initial signed doubled gap is model input.
    gtrace=[x[2]]
    sent=[]
    for t in range(4):
        if t in (1,2):assert plant(p,"replace",t,3)=="replaced"
        # Treat epoch and slot as current; retired records are not reused.
        lease=plant(p,"lease")
        old=plant(p,"observe")
        assert old[:2]==lease[:2] and tuple(old[2:])==x[:2]
        used=(policy(x) if arm=="local" else (1,1,-1,-1)[t])
        assert used in (-1,0,1) and lease[2]&3==3
        gen=lease[1]
        done=run([sys.executable,"-B",str(ROOT/"coordinator.py"),
                *map(str,(log,p,t,gen,used,int(t in lost),"direct",1))],capture_output=True,text=True)
        assert done.returncode==73 and not done.stdout,done.stderr
        # Decision side does not use the actual injected erasure selection;
        # its observable velocity change determines the gap increment.
        seen=plant(p,"observe")
        assert seen[:2]==[t+1,gen]
        pv,fv,g=x;pn,fn=seen[2:]
        x=(pn,fn,g+2*(fv-pv)+(pv-pn)-(fv-fn))
        assert x==step((pv,fv,g),used,t in lost) # Evaluator only.
        sent.append((t,gen,used))
        gtrace.append(x[2])
        if t==1:assert plant(aux,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    terminal,details=plant(p,"evaluate")
    assert tuple(terminal[:3])==x
    assert [tuple(z[:3]) for z in details]==sent
    with closing(open_db(log)) as db:
        assert db.execute("select count(*) from replies").fetchone()==(0,)
    assert plant(aux,"observe")[2:]==[0,0]
    return x[:2]==(0,0),max(map(abs,gtrace)),[a for t,g,a in sent]

def main():
    cases=[l for k in range(3) for l in combinations(range(4),k)]
    out={}
    with TemporaryDirectory() as name:
        for i,l in enumerate(cases):
            for arm in ("local","fixed"):
                h=Path(name)/(str(i)+arm);h.mkdir()
                out[(l,arm)]=native(h,l,arm)
    assert sum(s for (l,a),(s,m,c) in out.items() if a=="local")==11
    assert max(m for (l,a),(s,m,c) in out.items() if a=="local")==6
    assert {l for (l,a),(s,m,c) in out.items() if a=="fixed" and not s}=={(0,1),(2,3)}
    assert out[((1,2),"local")][:2]==(True,6)
    print("native separately owned plant: local fresh polling 11/11, cap 6; fixed diagnostic 9/11")
    print("all 88 coordinator replies erased, mixed epochs, side duties 22/22; loss pair (1,2) saturates cap")
if __name__=="__main__":main()
