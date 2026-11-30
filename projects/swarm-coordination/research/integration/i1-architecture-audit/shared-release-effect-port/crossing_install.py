from pathlib import Path
import sys
from contextlib import nullcontext
sys.path.insert(0,str(Path(__file__).resolve().parent/'crossing'))
from check import plant,step,pos,T,N,paired,bound
from release import Residual,Source,use,exact_reply
from itertools import product
from collections import Counter

SCOPE=('crossing-17','support-cell-3-1',8)
DEAD=8
def run(offset,actual_calendar,declared_calendar,receive,exit_first):
    w,side=plant(),plant()
    a,b=w.agents
    entered=4+offset
    cleared=None; released=None; turn=None
    expected=None if declared_calendar!=actual_calendar else bound(paired(actual_calendar))
    def authorize(cut):
        nonlocal released
        if released is not None:return
        if receive and cleared is not None:
            # Qualified portal discharge is not an exact historical receipt.
            rows=(Residual(('portal-clear',),cleared),)
        elif expected is not None:
            rows=tuple(Residual((o,d),4+o+d) for o,d in sorted(paired(declared_calendar)))
        else:
            rows=(Residual(('unknown-live-tail',),None),)
        def commit():
            nonlocal released
            # Execute the actual source rebind, not a promised future write.
            step(w,a=T.FORWARD)
            assert pos(a)==(3,1)
            released=cut
        assert exact_reply(rows) is None
        # The separate slot is still reserved; native execution scored below.
        source=Source(SCOPE,rows,0,exit_first,nullcontext,commit,lambda:None)
        _,chosen,_=use(source,cut)
        assert (chosen is not None)==(released==cut)
    for cut in range(12):
        if not exit_first: authorize(cut)
        if cut==entered or cut>entered and cut!=actual_calendar and 1<b.x<4:
            step(w,b=T.FORWARD)
            if b.x==4 and cleared is None: cleared=cut
        if cut==actual_calendar:
            step(side,a=T.LEFT)
            assert side.agents[0].dir==N.Direction.LEFT
            turn=cut
        if exit_first: authorize(cut)
    assert turn==actual_calendar and cleared is not None
    expect=cleared if receive else expected
    if expect is not None and not exit_first: expect+=1
    assert released==expect
    assert released is None or released>=cleared
    return ('deadline' if released is not None and released<=DEAD else
            'withheld' if released is None else 'late')
def main():
    c=Counter(run(o,actual,declared,p,phase) for o,actual,declared,p,phase in
              product(range(3),(5,7),(5,7,None),(False,True),(False,True)))
    print('Crossing, same release rule:',dict(sorted(c.items())))
    assert sum(c.values())==72 and c['withheld']==24
if __name__=='__main__':main()
