"""Old independent evidence becomes usable only under an enforced physical hold."""
from pathlib import Path
from contextlib import nullcontext
from sys import path
from itertools import product
from collections import Counter
from proof import plant,step,pos,N,T,Source,Residual,use
from activation_check import transport

def live(fence,side_deadline,retained,version):
    w=plant(); robot,blocker=w.agents
    robot.x,robot.y,robot.dir=2,1,N.Direction.RIGHT
    blocker.x,blocker.y,blocker.dir=4,1,N.Direction.LEFT
    w._recalc_grid()
    # A real independent occupancy read from the plant supplier before
    # the separate actor's forward request. The clock cut alone is stale.
    old_clear=pos(blocker)!=(3,1);assert old_clear
    promised_end=1
    # The other actor's existing move is a real obligation. A hold is not
    # admissible when it would silently displace its equal-cut deadline.
    can_install=fence and side_deadline>=2
    if not can_install:
        step(w,b=T.FORWARD)
        assert pos(blocker)==(3,1)
    else:
        step(w) # same cut passes; only the conflicting move is held
        assert pos(blocker)==(4,1)
    side,_,rx,tx=transport(4,True,False,True,('-','-','-'))
    assert side and (rx,tx)==(4,0)
    covered=retained and version and can_install and old_clear
    states=(Residual(('held clear',),1),) if covered else (
        Residual(('may be clear',),1),Residual(('may be occupied',),None))
    def issue():
        assert promised_end==1
        step(w,a=T.FORWARD)
        return pos(robot)==(3,1)
    go,_,_=use(Source(('cell-3-1','native'),states,1,True,nullcontext,issue,lambda:False),1)
    assert go==covered
    if can_install:
        if go:
            # Preserve the other robot's original obligation at the
            # modeled later deadline, not merely a radio report about it.
            step(w,a=T.LEFT)
            assert robot.dir==N.Direction.UP
            step(w,a=T.FORWARD)
            assert pos(robot)==(3,0)
        step(w,b=T.FORWARD)
    assert pos(blocker)==(3,1) and w._cur_steps<=side_deadline
    return go,can_install
def main():
    c=Counter(live(f,d,r,v) for f,d,r,v in product((False,True),(1,5),(False,True),(False,True)))
    assert sum(c.values())==16 and sum(n for k,n in c.items() if k[0])==1
    print('A prior scoped cell read plus enforced hold admits entry without a new byte.')
if __name__=='__main__':main()
