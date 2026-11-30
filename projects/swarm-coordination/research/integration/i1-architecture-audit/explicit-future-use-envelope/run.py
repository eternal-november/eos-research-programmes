from sys import path
from pathlib import Path
from contextlib import nullcontext
from itertools import product
from envelope import Envelope,World,smallest,covers,transport,revise
from release import Residual,Source,use,exact_reply
R=Path(__file__).resolve().parent
path.insert(0,str(R/'crossing'))
from check import plant,step,pos,T,paired

def capture(offset):
    w=plant()
    a,b=w.agents
    start=None
    for t in range(9):
        if t==4+offset or (start is not None and 1<b.x<4 and t!=5):
            step(w,b=T.FORWARD)
            if pos(b)==(2,1) and start is None: start=t
    assert start is not None and pos(b)==(4,1)
    rows=tuple(Residual((o,d),4+o+d) for o,d in sorted(paired(5)))
    def act():
        step(w,a=T.FORWARD)
        assert pos(a)==(3,1)
        return True
    r,_,_=use(Source(('cross','R',8),rows,8,True,nullcontext,act,lambda:False),8)
    assert r and exact_reply(rows) is None
    return start-4

def main():
    assert [capture(o) for o in range(3)]==[0,1,2]
    uses=('release','audit')
    early=Envelope(uses,(World(True,False,False),World(True,True,True)))
    either=Envelope(uses,(World(False,True,True),World(True,False,False)))
    late=Envelope(uses,(World(False,True,True),))
    only=Envelope(('release',),early.histories)
    assert smallest(only,4) is False
    assert smallest(early,4) is True
    assert smallest(either,4) is None
    assert smallest(either,5) is True
    assert smallest(late,5) is False
    # If the two windows only touch at equality, the pre-existing
    # required report keeps its charged bytes at the late cut.
    equality=Envelope(('release',),(World(True,True,True,False),))
    assert smallest(equality,5) is None
    # Nominally reflected catalog positions, unauthenticated at receiver.
    unqualified=Envelope(uses,(World(True,True,True,True,False),))
    assert smallest(unqualified,5) is None
    # With working early and late paths the on-demand choice avoids a
    # second transfer without erasing the due exact audit.
    w=World(True,True,True)
    a=transport(5,True,'audit',w,True,2)
    b=transport(5,True,'audit',w,False,2)
    assert a[:3]==b[:3]==(1,1,1) and a[-1]==b[-1]=='2'
    assert (a[4],a[5],b[4],b[5])==(4,0,5,1)
    # Adding a future exact use before capture and after capture are not
    # the same operation. At the latter cut the old choice is immutable.
    added=Envelope(('audit',),())
    assert revise(only,added,4,False)[0] is False
    assert not covers(only,4,False) # refusal leaves existing service covered
    assert revise(only,added,4,True)==(True,None)
    working=World(True,True,True)
    late_add=Envelope(('release',),(working,))
    assert revise(late_add,added,5,False)==(True,None)
    assert revise(late_add,Envelope(('audit',),(World(False,False,False),)),5,False)[0] is False
    print('Amendment: validate the installed reserve, not a new hindsight encoder.')
    print('Release, early audit, either-at-4, either-at-5, late-at-5:',False,True,None,True,False)
    print('Boundary: epoch equality and unqualified record fail; timely reserve avoids one paid retry.')
if __name__=='__main__': main()
