"""Consume recorded native projection, not fresh evaluator-only wall range."""
from fractions import Fraction as F
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys
from exact import query,direct,reflected

BOUND=F(21,10)
def supports(data,anchors):
    wall,first,second=data
    values=(first,second)
    out=[]
    for rows in anchors:
        D=[(x-values[i],y) for i,x,y in rows]
        # Check lower(t_x) >= wanted-wall via maximum(-t_x).
        cert=query(reflected(D),F(1),wall-BOUND)
        ref=direct(reflected(D),F(1),wall-BOUND)
        assert {"empty":None,"unsafe":False,"bounded":True}[cert[0]]==ref
        out.append(cert)
    if not out or all(r[0]=="empty" for r in out):return "missing-support"
    if any(r[0]=="unsafe" for r in out):return "hold"
    return "continue"

def registry(x):
    return [(0,2-x,F(3,5)),(1,4-x,F(-3,5))]

def run(path,obs,cutline,mode,real):
    with closing(sqlite3.connect(path,isolation_level=None)) as c:
        c.executescript("""create table grants(epoch int, cut_at int);
          create table performed(key primary key, displacement text, epoch int);
          create table observations(key primary key, epoch int, acquired int, sample text);""")
        c.execute("insert into grants values(2,1)")
        c.execute("insert into observations values('laser',2,0,?)",(str(obs),))
        c.execute("begin immediate")
        epoch,ready=c.execute("select epoch,cut_at from grants").fetchone()
        c.execute("insert into performed values('D',?,?)",("1",epoch)) # independent fixture task
        c.execute("commit")
        # Adapter projection carries a declared source witness. Its
        # identity is never inferred from the raw point coordinates.
        if mode=="paired":
            alternatives=[registry(cutline)]
            label=(2,0,1)
        elif mode=="unpaired":
            alternatives=[registry(cutline)[:1]]
            label=(2,0,1)
        elif mode=="ambiguous":
            alternatives=[registry(0),registry(1)]
            label=(2,0,1)
        elif mode=="stale":
            alternatives=[registry(0)]
            label=(1,0,1)
        elif mode=="late":
            alternatives=[registry(0)]
            label=(2,0,2)
        elif mode=="inconsistent":
            alternatives=[[(0,0,0),(1,6,0)]]
            label=(2,0,1)
        elif mode=="foreign-cut":
            alternatives=[registry(0)]
            label=(2,1,1)
        else:raise ValueError(mode)
        if label!=(epoch,0,ready):
            status="missing-support"
        else:
            status=supports(obs,alternatives)
        if status=="continue":
            # Controlled source model: one paid probe runs from x=0 to
            # x=21/10. No stock drive or lidar calibration implied.
            c.execute("begin immediate")
            assert c.execute("select epoch,cut_at from grants").fetchone()==(epoch,ready)
            c.execute("insert into performed values('O',?,?)",(str(BOUND),epoch))
            c.execute("commit")
           # Truth is independent evaluator output, used only after admit.
            assert real>=BOUND
        assert c.execute("select count(*) from performed where key='D'").fetchone()==(1,)
        return status

def main():
    rows=[[F(x) for x in line.split()] for line in Path(sys.argv[1]).read_text().splitlines()]
    assert len(rows)==2 and all(t[1:-1]==[5,4,6] for t in rows)
    with TemporaryDirectory() as f:
        p=Path(f)
        for i,wall,first,second,real in rows:
            for mode in ("paired","unpaired","ambiguous","stale","late","inconsistent","foreign-cut"):
                status=run(p/f"{i}-{mode}",(wall,first,second),int(i),mode,real)
                ref=("continue" if i==0 else "hold") if mode=="paired" else (
                     "hold" if mode in ("unpaired","ambiguous") else "missing-support")
                assert status==ref,(i,mode,status,ref)
            assert wall>=BOUND # raw-only rule: 5 would admit both
            assert real==3-i  # trusted fresh baseline if allowed
    print("same native age-valid wall point 5; independent fresh reference 3 or 2")
    print("14 source-gated fixture decisions: paired admits one; ambiguity/stale/cut/error handled, independent D always")
if __name__=="__main__":main()
