"""Independent physical-effect checker for the companion's held-in traces."""
import json
from dataclasses import dataclass
from collections import Counter
from pathlib import Path
from warehouse import A,B,D,E,N,S,W,GATE,plant,snap,pos

@dataclass(frozen=True)
class Pulse:
    cut:int
    kind:str
    issued:tuple # (actor, action numeric, grant)
    after:tuple

def rows():
    for line in Path('FROZEN_TRACES.txt').read_text().splitlines():
        if not line or not line[0].isdigit(): continue
        cut,side,trace=line.split(' ',2)
        yield int(cut),side,json.loads(trace)

def raw(fault_cut,side,commands,mutation):
    x=snap(plant.initial()); out=[]
    holder=W if side=='north' else E
    mover=N if side=='north' else B
    for k,a in enumerate(commands,1):
        by={'enter':(S,A.FORWARD,1),'left':(S,A.LEFT,2 if k>fault_cut else 1),
            'right':(S,A.RIGHT,2 if k>fault_cut else 1),'exit':(S,A.FORWARD,2),
            'west':(W,A.FORWARD,2),'east':(E,A.FORWARD,2),'wait':None}[a]
        if mutation=='request-only' and k==len(commands):by=None
        if mutation=='old-grant' and k==len(commands):by=(holder,A.FORWARD,1)
        acts=[] if by is None else [by]
        if (k==2 and mutation not in ('omitted-side','late-side')) or (
            k==3 and mutation=='late-side'):
            acts.append((D,A.FORWARD,0))
        x=plant.pulse(x,[(i,a) for i,a,g in acts])
        out.append(Pulse(k,'action',tuple((i,a.value,g) for i,a,g in acts),x))
        if k==fault_cut and mutation!='no-change':
            x=plant.pulse(x,[(mover,A.FORWARD)])
            out.append(Pulse(k,'fault',((mover,A.FORWARD.value,0),),x))
    return out

def audit(events,claimed):
    x=snap(plant.initial())
    installed=1; holder=None; blocked=None; latest=0; old_work={}
    for e in events:
        options=[(i,A(a)) for i,a,g in e.issued]
        if len({i for i,a in options})!=len(options):return 'two-commands'
        y=plant.pulse(x,options)
        if y!=e.after or y[0]!=x[0]+1:return 'source-mismatch'
        if len({a[:2] for a in y[1]})!=len(y[1]):return 'unsafe'
        if e.kind=='fault':
            if (e.cut!=latest or latest not in (1,2) or installed!=1
                 or pos(x,S)!=GATE or 'settle' in old_work or len(options)!=1):
                return 'bad-fault-order'
            m,a=options[0]
            if (m,a) not in ((N,A.FORWARD),(B,A.FORWARD)):return 'bad-fault'
            blocked=(2,1) if m==N else (2,3)
            if pos(y,m)!=blocked or pos(x,m)==blocked:return 'no-blocking-effect'
            holder=W if m==N else E
            installed=2
        elif e.kind=='action':
            if e.cut!=latest+1:return 'skipped-clock'
            if e.cut>6:return 'missed-deadline'
            latest=e.cut
            main=[(i,a,g) for i,a,g in e.issued if i!=D]
            if len(main)>1:return 'joint-slot'
            for i,a,g in e.issued:
                if i==D:
                    if g!=0:return 'side-authority'
                    if pos(x,D)!=(4,4) and pos(y,D)==(4,4):
                        old_work['side']=(e.cut,D,(4,4))
                    continue
                if g!=installed:return 'stale-grant' if blocked else 'missing-change'
                if i==S:
                    if 'clear' in old_work:return 'post-clear-motion'
                    if e.cut==1 and (A(a)!=A.FORWARD or pos(y,S)!=GATE):
                        return 'entry-not-real'
                    if e.cut>1 and A(a)==A.FORWARD and pos(y,S) not in ((2,1),(2,3)):
                        return 'unqualified-exit'
                    if pos(x,S)==GATE and pos(y,S) in ((2,1),(2,3)):
                        if blocked is None or pos(y,S)==blocked:return 'unqualified-exit'
                        old_work['clear']=(e.cut,S,pos(y,S))
                elif (i!=holder or 'clear' not in old_work or 'settle' in old_work
                      or A(a)!=A.FORWARD):return 'blocked-settlement'
                elif pos(x,i)!=GATE and pos(y,i)==GATE:
                    old_work['settle']=(e.cut,i,GATE)
        else:return 'unknown-event'
        x=y
    if blocked is None:return 'missing-change'
    if old_work.keys()!={'side','clear','settle'}:return 'unpaid-duty'
    if old_work['side'][0]>2 or max(r[0] for r in old_work.values())>6:return 'missed-deadline'
    if claimed!=old_work:return 'false-receipt'
    return 'accepted'

def main():
    counts=Counter()
    for cut,side,source in rows():
        good=raw(cut,side,source['trace'],'none')
        e=source['completed']; holder=W if side=='north' else E
        claimed={'side':(e['side'],D,(4,4)),
                 'clear':(e['clear'],S,(2,3) if side=='north' else (2,1)),
                 'settle':(e['settle'],holder,GATE)}
        assert audit(good,claimed)=='accepted'
        counts['accepted']+=1
        for variant,want in {'omitted-side':'unpaid-duty','request-only':'unpaid-duty',
                'old-grant':'stale-grant','late-side':'missed-deadline','no-change':'missing-change'}.items():
            changed=raw(cut,side,source['trace'],variant)
            verdict=audit(changed,claimed)
            assert verdict==want,(variant,verdict)
            assert max(q[0] for q in claimed.values())<=6 # naive report check still passes
            if variant in ('late-side','old-grant'):
                # Identical complete terminal native poses are not sufficient.
                assert good[-1].after==changed[-1].after
            counts[variant]+=1
        false=dict(claimed);false['settle']=(e['settle']-1,holder,GATE)
        assert audit(good,false)=='false-receipt'
        counts['false-receipt']+=1
    print(json.dumps(counts,sort_keys=True))

if __name__=='__main__':main()
