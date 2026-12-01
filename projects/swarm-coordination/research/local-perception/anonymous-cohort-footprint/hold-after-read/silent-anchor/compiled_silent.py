"""Mount native track exclusion under the unmodified observation-only image."""
from contextlib import contextmanager
from dataclasses import dataclass,replace
from itertools import product
import json,sys
from pathlib import Path
from subprocess import Popen,PIPE
import source
from episode import close,cells,Step,serialized
from silent_anchor import execute,exact
from live import BASE,FAULTS,evolve
from joined import change
from radio_io import Radio

@dataclass(frozen=True)
class State:
    original:tuple
    scope:str
    lost:bool
    reserve:object
    track:tuple=()
    phase:int=0
    work:int=0
    stopped:bool=False
    port:str=''
    result:str=''

class Port:
    CUT=2
    def menu(self,k):
        return (('listen',),('no-hold','guard-0','guard-1','guard-2','guard-3'),
                ('defer','move-0','move-1','move-2','move-3'))[k]
    def view(self,w,plane):
        if w.phase==1:
            return (None if w.lost else int(w.original[0]==0),w.scope,w.reserve)
        if w.phase==2:return w.port
        return w.result
    def transitions(self,w,action,plane):
        if w.phase==0:
            assert action=='listen'
            return tuple(replace(w,phase=1,track=evolve(w.original,x,None))
                         for x in FAULTS if w.scope=='intervening') if w.scope=='intervening' else (
                         replace(w,phase=1,track=w.original),)
        if w.phase==1:
            h=None if action=='no-hold' else int(action[-1])
            if h is not None and h==w.reserve:return ()
            return tuple(replace(w,phase=2,track=evolve(w.track,f,h),
                                 port='no-hold' if h is None else 'held') for f in FAULTS)
        assert w.phase==2
        if action!='defer' and int(action[-1])!=w.track.index(0):return ()
        return (replace(w,phase=3,work=7,result='owed' if action=='defer' else 'named'),)

def build():
    port=Port()
    root=frozenset(State(w,scope,loss,reserve) for w,scope,loss,reserve in
          product(BASE,('current','intervening'),(False,True),(None,0,1)))
    tails={}
    for cell in cells(port,root,'listen').values():
        for hold in port.menu(1):
            if not all(port.transitions(w,hold,'qualified') for w in cell):continue
            after,=cells(port,cell,hold).values()
            dests={s.track.index(0) for s in after}
            if len(dests)==1:break
        else:
            hold='no-hold'
            after,=cells(port,cell,hold).values()
            dests=set()
        selected='move-'+str(dests.pop()) if dests else 'defer'
        end,=cells(port,after,selected).values()
        tails[cell]={cell:Step(1,hold,()),after:Step(2,selected,()),end:Step(3,'done',())}
    def validate(scope,cell,stages):assert scope is port and all(v.phase==1 for v in cell)
    return close(port,root,{root:'listen'},1,tails,validate,
            'warehouse-track/v1/current-vs-intervening/member-before-effect/single-reserve')

@contextmanager
def child(img):
    with Popen([sys.executable,'-B',str(Path(__file__).with_name('serve_image.py'))],
               stdin=PIPE,stdout=PIPE,text=True) as p:
        def send(z):print(json.dumps(z),file=p.stdin,flush=True)
        def read():return json.loads(p.stdout.readline())
        send([serialized(img.scope,img.nodes).decode(),img.digest])
        assert read()==['ready']
        def query(*q):
            send(q)
            result=read()
            assert result[0]=='accepted',(q,result)
            return result[1]
        yield query
        p.stdin.close();assert p.wait(timeout=4)==0

def installed(img,wtruth,pre,post,scope,loss,reserve):
    with child(img) as call:
        w=source.prepare(wtruth);r=Radio(5)
        try:
            assert call('select',0)=='listen'
            source.pulse(w,4,'FORWARD')
            assert (w.agents[4].x,w.agents[4].y)==(8,7)
            cue=source.read(w,0,'member')
            obs=r.send('.125','A','B',bytes([cue]),loss)[2]
            if scope=='intervening':change(w,pre,None)
            call('observe',1,(obs[0] if obs is not None else None,scope,reserve))
            h=call('select',1)
            assert h=='no-hold' or h in ('guard-0','guard-1','guard-2','guard-3')
            guard=None if h=='no-hold' else int(h[-1])
            assert guard is None or guard!=reserve
            actual=change(w,post,guard)
            # The effect writer acknowledges the hold, not the latent
            # outcome of the potentially invisible exchange.
            call('observe',2,'held' if guard is not None else 'no-hold')
            action=call('select',2)
            assert r.send('.5','Side','B',b'D')[2]==b'D'
            if action=='defer':
                result='owed'
            else:
                t=int(action[-1])
                idx=next(i for i,a in enumerate(w.agents) if (a.x,a.y)==(source.X[t],4))
                source.pulse(w,idx,'FORWARD')
                assert idx==0 and w.agents[0].y==3
                result='named'
            call('observe',3,result)
            assert call('select',3)=='done'
            assert (w.agents[4].x,w.agents[4].y)==(8,7)
            return (result=='named',actual,tuple(r.tape))
        finally:r.close()

def main(folder):
    source.N,source.plant=source.load(folder)
    img=build();n=good=0
    # Exercise actual changed assignments and both possible received
    # membership values, not just an abstract positive row.
    for w,f,(scope,loss,reserve) in product(BASE,FAULTS,(
         ('current',False,None),('current',True,None),
         ('current',False,0),('current',False,1),('intervening',False,None))):
        args=w,(0,1) if scope=='intervening' else None,f,scope,loss,reserve
        a=installed(img,*args);b=execute(exact,*args)
        assert a==b,(args,a,b)
        n+=1;good+=a[0]
    assert (n,good)==(210,84)
    print('observation-only process pairs',n,'named effects',good)
    print('same generic compiler chooses the physical hold and the effected track without a second identity query')
    print('the effect receipt distinguishes named completion from a pending decision')

if __name__=='__main__':
    main(Path(sys.argv[1]).resolve())
