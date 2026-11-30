"""Separate authority transactions drive matching installed native receiver effects."""
import json,sys
from itertools import permutations,product
from pathlib import Path
from subprocess import run,Popen,PIPE
from tempfile import TemporaryDirectory
from lineage_index import R,View,compare_whole
from compact import Compact,Ranked

D=Path(__file__).resolve().parent
def src(path,op,*a,ex=0):
    p=run([sys.executable,"-B",str(D/"authority.py"),str(path),op,*map(str,a)],capture_output=True,text=True)
    assert p.returncode==ex,p.stderr
    if ex:
        assert not p.stdout and not p.stderr
        return None
    return json.loads(p.stdout)

def source(b,crash,shared):
    a,c,d,wrong=[b/x for x in "a c b wrong".split()]
    for path,identity in ((a,("A","O","P",0)),(c,("C","O","J",1)),(d,("B","S","Far",0)),(wrong,("X","O","J",1))):
        assert src(path,"start",*identity)=="ready"
    split=src(d,"change","")
    a1=src(a,"change","J")
    assert src(c,"take",a)=="no qualified named fence"
    assert src(d,"rejoin",c,"J")=="no qualified new owner"
    src(a,"seal","C",crash,ex={"before":73,"after":74}[crash])
    if crash=="before":
        assert src(a,"read",2) is None and src(a,"attempt")==["active","J"]
        assert src(c,"take",a)=="no qualified named fence"
        a2=src(a,"seal","C","normal")
    else:
        a2=src(a,"read",2)
        assert a2 is not None
    assert src(a,"attempt")=="closed" and src(a,"change","J")=="closed"
    assert src(wrong,"take",a)=="no qualified named fence"
    c1=src(c,"take",a)
    assert src(c,"attempt")==["active","Far"]
    assert src(a,"read",1)==a1 and src(a,"read",2)==a2
    b2=src(d,"rejoin",c,"Far" if shared else "J")
    heads=dict(src(k,"head") for k in (a,c,d))
    return [Ranked.read(x) for x in [a1,a2,c1,split,b2]],heads

def native(cap,shared,send,expected):
    with Popen([str(D/"radio/rotate"),str(cap),str(int(shared)),"0"],stdin=PIPE,stdout=PIPE,text=True) as p:
        snaps=[p.stdout.readline().split() for _ in range(3)]
        assert snaps==[["O=P","S=Far","I=Base"],["O=J","S=","I=Base"],["O=Far","S="+("Far" if shared else "J"),"I=Base"]],snaps
        p.stdin.write(f"2 {send} {expected or '-'}\n");p.stdin.flush()
        old,new,side,j,far,q,tx,last,held=map(int,p.stdout.readline().split())
        p.stdin.close()
        assert p.wait(timeout=6)==0 and (old,side,q,held)==(1,1,1,0)
        return new,tx,j,far

def disposition(rows,cap,due):
    o,s=(rows[k][1] for k in ("O","S"))
    if o!=s or cap>=5:return 2
    return 3 if due==3 else 0

def check(events,heads,delivery):
    ix=View();compact=Compact();seen=[]
    for r in delivery:
        ix.restore(events[r].raw);seen.append(events[r].raw)
        assert compact.add(events[r]) is None
        facts,names=compare_whole(seen)
        assert facts==ix.rows==compact.state and len(names)+len(ix.left)==len(seen)
        assert len(ix.left)==len(compact.pending)
        assert set(compact.latest)=={"O","S","I"}
        assert facts["I"]==("D","Base",None,None)
    return ix

def main():
    count=0
    with TemporaryDirectory() as t:
        d=Path(t)
        each=list(permutations(range(5)))+[(4,3,1,0),(4,2,3,0)]
        for k,(crash,shared) in enumerate(product(("before","after"),(False,True))):
            p=d/str(k);p.mkdir();events,heads=source(p,crash,shared)
            for order,cap,due in product(each,(4,5),(2,3)):
                v=check(events,heads,order)
                good=v.ready(heads)
                assert good==(len(order)==5)
                choice=disposition(v.rows,cap,due) if good else 0
                if good:
                    assert v.rows["O"]==("C","Far",("C",1),None)
                    assert v.edits==6
                    assert not v.left
                else:
                    assert v.rows["S"][1]=="" and not v.ready(heads)
                expected=v.rows["S"][1] if good else None
                result=native(cap,shared,choice,expected)
                assert result[:2]==(choice,4*bool(choice))
                count+=1
            if shared:
                # Old writer's activated binding is J; it is not the
                # right qualifier for B's actual Far rejoin after takeover.
                assert native(4,True,2,"Far")[:2]==(0,4)
    assert count==1952,count
    print("1952 native broker paths use actual named succession and two real fence-worker exit positions.")
    print("The fixed causal receiver, qualified key watermarks and whole reconstruction agree at every seen cut.")
    print("A lost predecessor defers only the new shared duty; the exact old return and independent report still execute.")
    print("The actual old writer refuses after sealing; the new owner and its descendant need the named durable fence.")
if __name__=="__main__":main()
