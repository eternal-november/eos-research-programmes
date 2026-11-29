"""Transfer bounded bridge to both native lifetime possibilities and an old report."""
from pathlib import Path
import sys
from bridge import Atom,Bridge,Edge,Move
from monitor import Duties

class Lifetime:
    def __init__(self,rows,with_event):
        self.rows=rows
        self.event=with_event
    def inputs(self,p):
        w,phase=p
        if phase is not None:return ()
        _,notice,frame=self.rows[w,-1]
        return (((frame,notice) if self.event else frame,p),)
    def condition(self,p):return p[1] is None
    def end(self,p):return bool(p[1] and p[1].done)
    def moves(self,p):
        return (Move(-1),Move(0,True),Move(1,True))
    def edge(self,p,m):
        w,_=p
        paid,_,_=self.rows[w,m.effect]
        if m.effect==-1:
            assert not paid
            return (Edge((w,Duties().at_cut(0,1,1,1)),True,True),)
        if paid:
            return (Edge((w,Duties().at_cut(1,1,1,1)),False,True),)
        return ()

def test(filename):
    rows={}
    for line in Path(filename).read_text().splitlines():
        w,m,paid,event,frame=line.split()
        rows[int(w),int(m)]=(bool(int(paid)),int(event),frame)
    assert len(rows)==6
    assert rows[0,-1][2]==rows[1,-1][2]
    initial=frozenset(Atom((w,None)) for w in (0,1))
    for allow in (False,True):
        rules=Lifetime(rows,allow)
        game=Bridge(rules)
        rank=game.rank(initial,1)
        # Direct reference partitions the successful native command table.
        cells={}
        for w in (0,1):
            label=next(iter(rules.inputs((w,None))))[0]
            paid={m for m in (0,1) if rows[w,m][0]}
            if label not in cells: cells[label]=paid
            else: cells[label]&=paid
        assert bool(rank)==all(cells.values())==allow
        if allow:
            for w in (0,1):
                label=next(iter(rules.inputs((w,None))))[0]
                m,_=game.choose(initial,1,label)
                assert rows[w,m.effect][0]
    print("Gazebo/SubT: six selected-native action leaves; equal pose alone fails, qualified deletion by cut pays both duties in both histories.")
    print("Without the lifetime observation, the native diagnostic still pays and withholding the old issue leaves the old duty pending.")
if __name__=="__main__":test(sys.argv[1])
