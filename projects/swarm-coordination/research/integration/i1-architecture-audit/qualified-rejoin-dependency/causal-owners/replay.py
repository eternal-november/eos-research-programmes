"""Two independently committed role bindings; one unchanged native effect plane."""
from itertools import permutations,product
from pathlib import Path
from subprocess import check_output,Popen,PIPE
from tempfile import TemporaryDirectory
import json,sys
from incremental import Event,Index,whole,START

P=Path(__file__).resolve().parent
def owner(db,*args):
    return json.loads(check_output([sys.executable,"-B",str(P/"owner.py"),str(db),*map(str,args)],text=True))

def produce(root,shared):
    A=root/"a"; B=root/"b"
    assert owner(A,"start","A","O","P")==owner(B,"start","B","S","Far")=="ready"
    split=owner(B,"move","")
    assert owner(B,"move","J" if shared else "Far")=="missing qualified parent"
    repair=owner(A,"move","J")
    parent=owner(A,"read",1)
    assert repair==parent
    assert owner(B,"remember",json.dumps(parent))=="recorded"
    rejoin=owner(B,"move","J" if shared else "Far")
    assert rejoin==owner(B,"read",2)
    # Each separate owner fixes its own terminal source stage for this mission.
    # No requester or observer has a writable connection to either store.
    heads=dict([owner(A,"head"),owner(B,"head")])
    return tuple(map(Event.from_raw,(repair,split,rejoin))),heads

def native(cap,shared,choice,witness):
    with Popen([str(P/"radio/rejoin"),str(cap),str(int(shared)),"0"],stdin=PIPE,stdout=PIPE,text=True) as d:
        snaps=[d.stdout.readline().split() for _ in range(3)]
        assert snaps==[["O=P","S=Far","I=Base"],["O=J","S=","I=Base"],["O=J","S="+("J" if shared else "Far"),"I=Base"]]
        d.stdin.write(f"2 {choice} {witness or '-'}\n");d.stdin.flush()
        o,s,i,j,far,q,tx,last,held=map(int,d.stdout.readline().split())
        d.stdin.close()
        assert d.wait(timeout=6)==0 and o==i==1 and q==1 and held==0
        return s,tx,j,far,o,i

def direct(state,cap,due):
    # Equivalent factored scheduling with the same verified closure.
    if not state:return 0
    if state["O"]!=state["S"] or cap>=5:return 2
    return 3 if due==3 else 0

def result(events,heads,order):
    x=Index(); prefix=[]
    for i in order:
        r=events[i]
        prefix.append(r)
        x.add(r)
        state,seen,scan=whole(prefix)
        assert x.forward==state
        assert x.publications==len(seen)
        assert x.inverse["Base"]=={"I"}
        assert len(x.missing)==len(set(e.id for e in prefix)-seen)
    return x

def main():
    traces=0
    with TemporaryDirectory() as p:
        for shared in (False,True):
            root=Path(p)/str(shared);root.mkdir()
            events,heads=produce(root,shared)
            phases=list(permutations((0,1,2)))+[(2,1),(1,2)]
            for cap,due,order in product((4,5),(2,3),phases):
                x=result(events,heads,order)
                committed=x.closed(heads,("A","B"))
                assert committed==(0 in order)
                if committed:
                    assert not x.missing
                    assert x.component("J")==(("O","S") if shared else ("O",))
                    assert x.edge_edits==4 and x.parent_checks==2
                else:
                    assert x.head["B"]==1 and x.component("J")==()
                    assert x.forward["S"]=="" and x.component("Base")==("I",)
                dest=x.forward["S"] if committed else None
                choice=direct(x.forward if committed else None,cap,due)
                s,tx,*_=native(cap,shared,choice,dest)
                assert s==choice and tx==4*bool(choice)
                traces+=1
            if shared:
                # Last available B endorsement and stale A row masquerade
                # as a consistent pair. The actual old result uses J.
                old_view={**START,"S":"J"}
                assert direct(old_view,4,2)==2
                assert native(4,True,2,"J")[:2]==(0,4)
    print(f"{traces} native paths and distinct writer states: delayed cross-parent buffers only dependent work.")
    print("A cached old endpoint plus new rejoin would spend four bytes without new service in the shared tight case.")
    print("Causal closure permits all valid late admissions; missing parent does not stop the independently scored report.")
    print("Same-information whole closure and the incremental received-prefix index agree at every observed cut.")
if __name__=="__main__":main()
