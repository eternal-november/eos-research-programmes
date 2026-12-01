"""Development port: one early membership receipt, no final sensor/radio."""
from itertools import product
from pathlib import Path
from live import BASE, FAULTS, evolve
from joined import change
import source
from radio_io import Radio

def fits_duty(cut,mode,reserved=None):
    """No target or held track is read from the actual live assignment."""
    b=[w for w in BASE if cut is None or int(w[0]==0)==cut]
    if mode=='intervening':
        b=[evolve(w,g,None) for w,g in product(b,FAULTS)]
    choices=[]
    for h in (None,0,1,2,3):
        if h is not None and h==reserved:continue
        to={evolve(w,g,h).index(0) for w,g in product(b,FAULTS)}
        if len(to)==1:choices.append((h,to.pop()))
    if not choices:return None
    return min(choices,key=lambda z:((-1 if z[0] is None else z[0]),z[1]))

def exact(cut,mode,reserved=None):
    """Independent whole-word reachability with arbitrary admissible requests."""
    arms=[]
    for h in (None,0,1,2,3):
        if h is not None and h==reserved:continue
        terminal=[]
        for w,g,f in product(BASE,FAULTS if mode=='intervening' else (None,),FAULTS):
            if cut is not None and int(w[0]==0)!=cut:continue
            a=list(w)
            if g:a[g[0]],a[g[1]]=a[g[1]],a[g[0]]
            if f and h not in f:a[f[0]],a[f[1]]=a[f[1]],a[f[0]]
            terminal.append(a.index(0))
        if terminal and len(set(terminal))==1:arms.append((h,terminal[0]))
    return arms[0] if arms else None

def execute(policy,rtruth,uno,dos,scope,erased,reserve):
    w=source.prepare(rtruth)
    r=Radio(5)
    try:
        source.pulse(w,4,'FORWARD')
        assert (w.agents[4].x,w.agents[4].y)==(8,7)
        cue=source.read(w,0,'member')
        observed=r.send('.125','A','B',bytes([cue]),erased)[2]
        assert observed is None or observed==bytes([cue])
        public=observed[0] if observed else None
        # The event slot is public: no permission to infer which exchange occurred.
        if scope=='intervening':change(w,uno,None)
        planned=policy(None if observed is None else public,scope,reserve)
        guard=planned[0] if planned is not None else None
        after=change(w,dos,guard)
        # No additional packet or identity-dependent sensor.
        old_diag=r.send('.5','Side','B',b'D')
        assert old_diag[2]==b'D' and (w.agents[4].x,w.agents[4].y)==(8,7)
        if planned is None:
            return False,after,tuple(r.tape)
        track=planned[1]
        body=next(i for i,a in enumerate(w.agents) if (a.x,a.y)==(source.X[track],4))
        source.pulse(w,body,'FORWARD')    # purely physical track command
        assert body==0 and w.agents[0].y==3
        return True,after,tuple(r.tape)
    finally:r.close()

def main(folder):
    source.N,source.plant=source.load(folder)
    for b,scope,reserve in product((None,0,1),('current','intervening'),(None,0,1)):
        assert fits_duty(b,scope,reserve)==exact(b,scope,reserve)
    adaptive=fits_duty
    n=good=fenced=other=0
    for scope,erased,reserve in product(('current','intervening'),(False,True),(None,0,1)):
        for w,f in product(BASE,FAULTS):
            for g in FAULTS if scope=='intervening' else (None,):
                a=execute(adaptive,w,g,f,scope,erased,reserve)
                b=execute(exact,w,g,f,scope,erased,reserve)
                assert a==b
                assert a[0]==(scope=='current' and not erased and reserve!=w.index(0))
                n+=1;good+=a[0]
                fenced+=bool(a[0] and a[1]=='guarded')
                other+=bool(a[0] and a[1]=='exchanged')
    assert (n,good,fenced,other)==(1764,84,42,28)
    print('native pairs',n,'named effects',good,'fenced swaps',fenced,'unaffected swaps',other)
    print('no read after partition; a current one-bit anchor is reusable only through actual scoped physical exclusion')
    print('all uncued, already ambiguous, or already booked anchors leave the named act pending; prior independent work retained')

if __name__=='__main__':
    import sys
    main(Path(sys.argv[1]).resolve())

