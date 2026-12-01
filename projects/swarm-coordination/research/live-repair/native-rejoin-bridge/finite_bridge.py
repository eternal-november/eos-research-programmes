"""Draft finite predecessor bridge on actual qualified rejoin receipts.
Published Algorithm 1 motivates the recurrence; this is not full Spectra.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from replay import produce,result,native

def predecessor(clock,due,publication_cut,names,cap):
    # A shortest forced bridge to the new work is an ascending winning
    # layer over explicitly represented old-policy time cuts.
    won={}
    for now in reversed(range(clock,due+1)):
        guard=now>=publication_cut and names is not None
        if guard and (now==3 or names[0]!=names[1] or cap>=5):
            won[now]=(1,now)
        elif now+1 in won:
            depth,entry=won[now+1];won[now]=(depth+1,entry)
    return won[clock][1] if clock in won else 0

def reference(due,publication_cut,names,cap):
    if names is None:return 0
    for ready in (2,3):
        if publication_cut<=ready<=due:
            if ready==3 or names[0]!=names[1] or cap>=5:return ready
    return 0

def run():
    all_cases=[]
    with TemporaryDirectory() as d:
        for shared in (False,True):
            path=Path(d)/str(shared);path.mkdir()
            events,heads=produce(path,shared)
            for cap,due,order,finish in product((4,5),(2,3),((2,1),(2,1,0)),(2,3,4)):
                x=result(events,heads,order)
                names=(x.forward['O'],x.forward['S']) if x.closed(heads,('A','B')) else None
                assert predecessor(2,due,finish,names,cap)==reference(due,finish,names,cap)
                choice=predecessor(2,due,finish,names,cap)
                fact=native(cap,shared,choice,names[1] if choice else None)
                assert fact[0]==choice and fact[1]==4*bool(choice) and fact[-2:]==(1,1)
                all_cases.append((bool(choice),choice==3))
    print(len(all_cases),sum(a for a,b in all_cases),sum(b for a,b in all_cases))
    print('bounded live synthesis may forgo the later duty; earlier actual native work still settles')
if __name__=='__main__':run()
