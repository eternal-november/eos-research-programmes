"""Live named opportunity and later, separately scoped audit."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from contextlib import closing
import sqlite3,sys,runpy,json
from replay import support

# The eight restored source files are immutable on disk. A minimal harness
# overlay retains the exact admission code and adds an optional B refusal.
def load_probe(base):
    p=base/"appointment.py"
    s=p.read_text()
    transforms={
        "def execute(root, phase, use_sibling, disclose, operative, clear, delegation):":
        "def execute(root, phase, use_sibling, disclose, operative, clear, delegation, accepts):",
        "    if good and can_act and operative and local_clear:":
        "    eligible=bool(good and can_act and operative and local_clear)\n    if eligible and accepts:",
        "assert moved == bool(exact_local and delegation and operative and clear)":
        "assert eligible == bool(exact_local and delegation and operative and clear)\n    assert moved == bool(eligible and accepts)",
        "rescue_position=(actor.x,actor.y), rescue=moved, side_position=(2,1))":
        "rescue_position=(actor.x,actor.y), rescue=moved, side_position=(2,1), deployed=eligible)",
    }
    for a,b in transforms.items():
        assert s.count(a)==1
        s=s.replace(a,b)
    ns={"__name__":"qualification_probe"}
    exec(compile(s,str(p),"exec"),ns)
    return ns["execute"]

def register(p,eligible,moved,accepts,export):
    # The state owner records original opportunity before changing the
    # current administrative power. Separate scopes are fixture policy.
    with closing(sqlite3.connect(p)) as d:
        d.executescript("""create table duty(id text primary key, actor text, eligible int, acted int);
          create table role(scope text primary key, holder text);
          create table delegation(scope text primary key, issuer text);""")
        d.execute("insert into duty values ('B-appointment','B',?,?)",(eligible,moved))
        d.execute("insert into role values ('next-visit',?)",("C" if moved else "B",))
        d.commit()
        # Future power is consumed here: C can actually write a follow-on grant,
        # not merely claim a change in its record. A native motion is not
        # inferred from this grant (the next effect is outside the fixture).
        cursor=d.execute("""insert into delegation
            select scope,holder from role where scope='next-visit' and holder='C'""")
        assert cursor.rowcount==int(moved)
        d.commit()
    with closing(sqlite3.connect(p)) as d:
        actor,available,acted=d.execute("select actor,eligible,acted from duty where id='B-appointment'").fetchone()
        holder,=d.execute("select holder from role where scope='next-visit'").fetchone()
        assert (available,acted)==(eligible,moved)
        assert not acted or accepts
        grade=actor if available and not acted else ""
        msg=(holder,moved,None if not export else (bool(available),actor))
        return msg,frozenset(grade)

def main():
    base=Path(sys.argv[1]).resolve()
    execute=load_probe(base)
    rows=[]
    for phase,disclose,accepts in product(("after-stage","after-commit"),(0,1),(0,1)):
        with TemporaryDirectory() as d:
            root=Path(d)
            r=execute(root,phase,0,disclose,1,1,1,accepts)
            assert r["side_position"]==(2,1)
            out=[]
            for export in (0,1):
                msg,g=register(root/f"audit-{export}.db",r["deployed"],r["rescue"],accepts,export)
                out.append((msg,g))
            rows.append((phase,disclose,accepts,r,*out))
    coarse_true=[(co,g) for _,_,_,_,(co,g),_ in rows]
    fine_true=[(fi,g) for _,_,_,_,_,(fi,g) in rows]
    k=support(coarse_true)
    j=support(fine_true)
    assert all(not s for s in k.values())
    false_charges=0
    for _,_,_,r,(co,g),(fi,h) in rows:
        assert h==g and j[fi]==g
        if not co[1] and not g:false_charges+=1
    assert false_charges==6
    pos=[r for phase,dis,a,r,_,_ in rows if phase=="after-stage" and dis==1 and not a][0]
    absent=[r for phase,dis,a,r,_,_ in rows if phase=="after-stage" and dis==0 and not a][0]
    assert pos["native_source"]==absent["native_source"] and pos["deployed"] and not absent["deployed"]
    assert pos["rescue_position"]==absent["rescue_position"]==(1,1)
    print("Eight live native administrative branches: exactly one charges B under the qualified modeled law.")
    print("All branches preserve the independent native movement; only actual lawful execution gives C its next grant.")
    print("Hiding the qualified decision-cut evidence makes all charges infeasible; six false charges under missed-motion alone.")
if __name__=="__main__":main()
