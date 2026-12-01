"""Compile a locally dispatched shared prefix against the demanded later brake."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from dataclasses import dataclass,replace
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from episode import Cursor,Reject,Step,close,cells,serialized
import formation_rolling as r

GOOD='launch-compatible-prefix'
OLD='launch-old-fast-prefix'

@dataclass(frozen=True)
class Node:
    rate:int
    received:object
    held:object
    phase:int=0
    work:int=0
    stopped:bool=False
    progress:Q=Q(0)
    velocity:Q=Q(0)
    grade:str='not-started'

class Port:
    CUT=1
    def __init__(self,detail):
        self.detail=detail
    def menu(self,cut):
        return (GOOD,OLD) if cut==0 else ('continue','brake')
    def local(self,rate,end):
        required=r.T-r.X+(1-r.V)**2/(2*rate)+r.R
        value=(end is not None and end>required) if self.detail=='through-use' else str(end)
        return ('cut',rate,value)
    def view(self,s,plane):
        if s.phase==1:return self.local(s.rate,s.received)
        assert s.phase==2
        return ('queried-outcome',s.grade)
    def transitions(self,s,a,plane):
        if s.phase==0:
            if a==GOOD:x,v=r.X,r.V
            elif a==OLD:x,v=Q(45,32),Q(1,2)
            else:raise AssertionError(a)
            # Always safe to stop in the weakest possible successor, even
            # if current communication evidence is lost at the same cut.
            if x+v*v/(2*s.rate)>=r.L:return ()
            return (replace(s,phase=1,progress=x,velocity=v),)
        assert s.phase==1
        q=r.T-s.progress+(1-s.velocity)**2/(2*s.rate)
        if a=='continue':
            if (s.received is None or s.held is None or s.received>s.held or
                s.received<=q+r.R or q+r.END+r.f.BYTE_DELAY>r.DEADLINE):return ()
            grade='survey-confirmed-side-settled'
        elif a=='brake':
            if s.progress+s.velocity**2/(2*s.rate)>=r.L:return ()
            grade='survey-owed-side-settled'
        else:raise AssertionError(a)
        # Terminal bit closes the local action, not all mission work.
        return (replace(s,phase=2,work=7,grade=grade),)

def compile_worlds(port,first=GOOD):
    terms=(None,r.source.SHORT,r.source.LONG)
    origins=frozenset(Node(a,h,g) for a,h,g in product((4,8),terms,terms)
                      if h is None or h==g)
    next_cells=cells(port,origins,first)
    tails={}
    for group in next_cells.values():
        action=('continue' if all(port.transitions(s,'continue','qualified') for s in group)
                else 'brake')
        final=frozenset(q for s in group for q in port.transitions(s,action,'qualified'))
        tails[group]={group:Step(1,action,()),final:Step(2,'done',())}
    def check(p,b,tail):
        assert all(s.phase==1 and s.progress==r.X and s.velocity==r.V for s in b)
    return close(port,origins,{origins:first},1,tails,check,
                 f'native-survey/v2/short-rail/shared-capacity-4-8/T15-8/{port.detail}')

def execute(port,image,args):
    cur=Cursor.load(serialized(image.scope,image.nodes),image.digest)
    first=cur.action(0)
    assert first==GOOD
    def decide(term,x,v,rate):
        # The fixed simulator clock and the local current status supply
        # the admitted cut. Pose and speed must identify the calibrated plane.
        assert abs(x-(r.X+v*r.DT/2))<Q(1,10**10) and v==r.V
        cur.cross(1,port.local(int(rate),term))
        a=cur.action(1)
        assert a in ('continue','brake')
        try:cur.cross(2,('queried-outcome','invented'))
        except Reject:pass
        else:raise AssertionError('invented source report accepted')
        return a=='continue'
    tr=r.exercise(decide,*args,armed=first)
    cur.cross(2,('queried-outcome','survey-confirmed-side-settled' if tr[0] else 'survey-owed-side-settled'))
    assert cur.action(2)=='done'
    return tr

if __name__=='__main__':
    full,small=Port('full'),Port('through-use')
    images=compile_worlds(full),compile_worlds(small)
    try:compile_worlds(small,OLD)
    except Reject as why:assert str(why)=='action not total'
    else:raise AssertionError('previous fast prefix accepted despite weakened possible brake')
    n=b=0
    norm=product((r.source.SHORT,r.source.LONG),(Q(49,16),Q(25,8)),
                 ('current','lost','stale'),(Q(4),Q(8)))
    replay=((r.source.LONG,Q(25,8),'current',Q(i),True) for i in (4,8))
    for args in (*norm,*replay):
        a=execute(full,images[0],args);z=execute(small,images[1],args)
        reference=r.exercise(r.exact_guard,*args,armed=GOOD)
        assert a==z==reference
        b+=a[0] is not None;n+=1
    print(n,b,*(len(im.nodes) for im in images))
    print('old fast prefix rejected before native launch; shared launch not chosen using actual hidden brake rate')
    print('native outcomes and dependent charges agree with direct local reference for both projected images')
