"""Native RF callback and RWARE effect on the same declared cut."""
from sys import path
from pathlib import Path
from subprocess import check_output
from contextlib import nullcontext
from itertools import product
from collections import Counter
from release import Residual,Source,use,exact_reply
R=Path(__file__).resolve().parent
path.insert(0,str(R/'crossing'))
from check import plant,step,pos,T,paired

def trial(cal,o,cap,ask,first,link,known):
    w=plant()
    a,b=w.agents
    cleared=None
    start=4+o
    for t in range(9):
        if t==start or t>start and t!=cal and 1<b.x<4:
            step(w,b=T.FORWARD)
            if b.x==4: cleared=t
    sent=ask and cleared is not None
    report,side,debit,tx=map(int,check_output([str(R/'release_transport'),str(cap),
                            str(int(sent)),str(int(first)),str(int(link))],text=True).split())
    assert debit==2*report+4*side
    assert tx==2*sent # paid attempted send even if delivery lost
    if cap==4: assert not (report and side)
    if report:
        assert cleared is not None
        rows=(Residual(('actual-cleared',),cleared),)
    elif known:
        rows=tuple(Residual(('bounded-tail',k,d),4+k+d) for k,d in sorted(paired(cal)))
    else:
        rows=(Residual(('unqualified-tail',),None),)
    assert exact_reply(rows) is None   # no exact original effect reply from either path
    def move():
        step(w,a=T.FORWARD)
        return pos(a)==(3,1)
    result,chosen,_=use(Source(('support-cell',8),rows,8 if side else None,True,
                         nullcontext,move,lambda:False),8)
    assert (chosen is not None)==result
    assert result==(bool(side) and (bool(report) or known and cal==5))
    assert not result or cleared is not None
    return bool(side),result,report,debit,tx

def main():
    counts=Counter()
    for cal,o,cap,ask,first,link,known in product((5,7),range(3),(4,6),(False,True),
                                                 (False,True),(False,True),(False,True)):
        side,both,*_=trial(cal,o,cap,ask,first,link,known)
        counts['both' if both else 'side only' if side else 'no side at deadline']+=1
    # Nontrivial same supported-source distinction: at the low cap and a
    # qualified calendar, there is a genuine joint service path using
    # no terminal packet. Without a time proof, no order fits.
    for o in range(3):
        assert trial(5,o,4,False,False,True,True)==(True,True,0,4,0)
        assert not any(trial(5,o,4,send,order,True,False)[1]
                       for send,order in product((False,True),repeat=2))
    # A wider capacity recovers the two realizable changed-calendar
    # branches, not the case where the robot was actually still inside.
    assert [trial(7,o,6,True,True,True,True)[1] for o in range(3)]==[True,True,False]
    assert sum(counts.values())==192
    print(dict(sorted(counts.items())))
    print('Four-byte cap: qualified bound can preserve both duties; a mandatory terminal packet cannot.')
if __name__=='__main__':main()
