from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys
from native import CAP,available,menu,start,transitions,view
from search import advance,direct,make
from coordinator import open_db,plant
from plant import connect
from brake import step

def effect_local(mask,x,t,horizon):
    # Independent nonadaptive finite schedules: after the varying grant,
    # the published widening is fixed; there is no future unknown fault.
    possible=[]
    for seq in product((1,-1,0),repeat=max(0,horizon-t+1)):
        now=x
        for k,a in enumerate(seq,t):
            permitted=mask if k==t else 3
            if a and (permitted & (2 if a==1 else 1))==0:break
            now=step(now,a,False,True)
            if now is None or abs(now[2])>CAP:break
        else:
            if now[:2]==(0,0):possible.append(seq)
    return tuple(a for a in menu(t) if any(row and row[0]==a for row in possible))

def source(root,grip,mode,lost,short,crash):
    p=root/'actuator'; j=root/'coordinator'; d=root/'side'
    assert plant(p,'start')==plant(d,'start','side')=='ready'
    with connect(p) as db: db.execute('update plant set p=2,f=2')
    assert plant(p,'replace',1,2)=='replaced'
    # First recovery, on the current grant; both residual duties are live.
    assert plant(p,'lease')==[0,1,2]
    init=start(lost)
    solve=make(mode,'declared',3 if short else 4)
    # In the adverse envelope the planner must not claim a winning root.
    if mode=='timely' and not lost and not short:
        assert solve(init)==direct(init,'declared',mode)==(1,)
    else: assert solve(init)==()
    # The single first-brake repair is authorized independently: replay
    # its committed prefix even in controls where no joint guarantee exists.
    def issue(slot,k,a,e=False,die=False):
        script=Path(__file__).with_name('coordinator.py')
        r=subprocess.run([sys.executable,'-B',str(script),str(j),str(p),
            str(slot),str(k),str(a),str(int(e)),'direct',str(int(die))],capture_output=True,text=True)
        assert r.returncode==(73 if die else 0),r.stderr
        return None if die else json.loads(r.stdout)
    issue(0,1,1,lost,crash)
    assert plant(p,'observe')==[1,1,2 if lost else 1,2]
    with open_db(j) as db:
        assert db.execute("select count(*) from replies").fetchone()[0]==int(not crash)
    assert plant(p,'replace',2,grip)=='replaced'
    assert plant(p,'apply',1,1,1,0,'direct')==['denied']
    # Live read from effect owner after fault, or delivery held past cut.
    lease=plant(p,'lease')
    assert lease==[1,2,grip]
    qual=lease[2] if mode=='timely' else None
    actual=next(s for s in init if s.grip==grip)
    actual=transitions(actual,1,'declared')[0]
    observed=tuple(plant(p,'observe')[2:])
    key=(2,observed,qual,False)
    assert key==view(actual,mode)
    b=next(z for z in advance(init,1,'declared',mode) if view(next(iter(z)),mode)==key)
    horizon=3 if short else 4
    a=solve(b)
    assert a==direct(b,'declared',mode,horizon)
    expected=effect_local(grip,actual.speeds,2,horizon)
    assert a==(expected if mode=='timely' else ())
    trace=[]
    if a:
        assert a==((-1,) if grip==1 else (1,))
        out=issue(1,2,a[0]); trace.append(a[0])
        actual=transitions(actual,a[0],'declared')[0]
        assert out==[*actual.speeds,2]
        assert plant(p,'apply',1,2,a[0],0,'direct')==['denied']
    # The disjoint obligation is live and completes at this cut even
    # when no main action can be certified.
    assert plant(d,'apply',0,0,1,0,'direct')==[0,0,-1,1]
    if a:
        assert plant(p,'replace',3,3)=='replaced'
        for t in (3,4):
            o=plant(p,'observe')
            assert (o[0],o[1],tuple(o[2:]))==(t-1,3,actual.speeds[:2])
            c=solve(frozenset({actual}))
            assert c==direct(frozenset({actual}),'declared',mode)
            assert c==effect_local(3,actual.speeds,t,4)
            n=c[0]; trace.append(n)
            actual=transitions(actual,n,'declared')[0]
            assert issue(t-1,3,n)==[*actual.speeds,t]
        assert plant(p,'observe')==[4,3,0,0]
    else:
        # Refusal is a physical no-brake continuation, not a stopped
        # simulation clock. The actuator processes each idle slot.
        for t in range(2,horizon+1):
            if t==3: assert plant(p,'replace',3,3)=='replaced'
            actual=transitions(actual,0,'declared')[0]
            out=issue(t-1,2 if t==2 else 3,0)
            assert out==[*actual.speeds,t]
    # Evaluator alone may inspect the full trace.
    truth,events=plant(p,'evaluate')
    assert len(events)==horizon
    assert a or all(row[2]==0 for row in events[1:])
    assert bool(a)==(truth[:2]==[0,0])
    return bool(a),trace

def main():
    rows=Counter()
    for grip,mode,lost,short,crash in product((1,2),('timely','late'),(False,True),(False,True),(False,True)):
        with TemporaryDirectory() as d:
            ok,trace=source(Path(d),grip,mode,lost,short,crash)
        assert ok==(mode=='timely' and not lost and not short)
        rows['source histories']+=1; rows['stops verified']+=ok
        rows['side stops verified']+=1; rows['verified after coordinator exit']+=ok and crash
        if ok:rows['after fault '+str(grip)+' trace '+str(tuple(trace))]+=1
    # The local oracle can succeed under either authority when timely;
    # neither directional decision is legal in both.
    assert not set(effect_local(1,(1,2,1),2,4)) & set(effect_local(2,(1,2,1),2,4))
    print(json.dumps(rows,sort_keys=True))
if __name__=='__main__':main()
