"""Native fixed-roster experiment; restrict motion/authority to declared windows."""
from itertools import product
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(sys.argv[2]).resolve()))
import cascade as c

LEFT,RIGHT,XL,XR,SIDE=range(5)
N=4
TOP=9
BXS=(XL,XR)

def prepare():
    w=c.make(17,2,(3,TOP+1),c.D.UP,'dict-absolute',False)
    c.native.Agent.counter=0
    roster=((3,TOP+1,c.D.UP),(7,TOP+1,c.D.UP),
            (2,TOP,c.D.RIGHT),(8,TOP,c.D.LEFT),(1,13,c.D.RIGHT))
    w.agents=[c.native.Agent(x,y,d,0) for x,y,d in roster]
    w.n_agents=len(roster)
    w.max_steps=80
    w._recalc_grid()
    return w

def stage(w,row,blocked,producer,cut,force=None,oracle=False):
    c.pulse(w,{BXS[blocked]:c.A.FORWARD})
    assert c.at(w,BXS[blocked])==(c.XS[blocked],row)
    f=c.frame(w,producer,cut)
    assert c.admits(f,producer,cut,7*cut+1)
    data=json.loads(f.payload)
    if oracle:
        attempt=force # stronger admissible comparison: reveal both choices only after restaging
    else:
        x,y=data['self']['location']['values']
        assert x==c.XS[producer] and y==row+1
        attempt=1-producer if data['sensors'][7]['has_agent'][0] else producer
        assert attempt==1-blocked
    u={SIDE:c.A.FORWARD}
    if attempt is not None and c.at(w,attempt)==(c.XS[attempt],row+1):
        u[attempt]=c.A.FORWARD
    c.pulse(w,u)
    assert c.at(w,SIDE)==(cut+2,13)
    paid=c.paid_at(w,(LEFT,RIGHT),row)
    return paid

def rearm(w,row,blocked,schedule):
    # The blockage agents advance natively, alternate which side of the
    # same track they stage on, and never teleport. Their 5 cuts are fixed.
    assert len(schedule)==5
    b,u=BXS[blocked],BXS[1-blocked]
    bx,ux=c.at(w,b)[0],c.at(w,u)[0]
    bd,ud=w.agents[b].dir,w.agents[u].dir
    turn_up={c.D.RIGHT:c.A.LEFT,c.D.LEFT:c.A.RIGHT}
    turn_in={c.D.RIGHT:c.A.RIGHT,c.D.LEFT:c.A.LEFT}
    p=[{b:c.A.FORWARD,u:turn_up[ud]},
       {b:turn_up[bd],u:c.A.FORWARD},
       {b:c.A.FORWARD,u:c.A.FORWARD},
       {b:c.A.FORWARD,u:turn_in[ud]},
       {b:turn_in[c.D.LEFT if bd==c.D.RIGHT else c.D.RIGHT]}]
    for mask,commands in zip(schedule,p):
        assert mask in range(4)
        for i in (LEFT,RIGHT):
            if mask>>i&1 and c.at(w,i)[1]>row-1:
                commands[i]=c.A.FORWARD
        c.pulse(w,commands)
    assert c.at(w,b)==(bx+(1 if bd==c.D.RIGHT else -1),row-2)
    assert c.at(w,u)==(ux,row-2)
    return tuple(i for i in (LEFT,RIGHT) if c.at(w,i)==(c.XS[i],row-1))

def full_rearm(blocked):
    # Only the previously paid mover starts one square from the next berth.
    return (1<<(1-blocked),1<<blocked,1<<blocked,0,0)

def run(bits):
    w=prepare()
    producer=LEFT
    for cut,block in enumerate(bits):
        row=TOP-2*cut
        paid=stage(w,row,block,producer,cut)
        assert paid==1-block
        producer=paid
        if cut+1<len(bits):
            assert rearm(w,row,block,full_rearm(block))==(LEFT,RIGHT)
    return w._cur_steps

def compare():
    # All interlocked joint mover command schedules in the five compulsory blocker
    # restaging cuts, with <=3 requested translations. An authenticated
    # future cue cannot improve this search once that future is revealed
    # after the reserve has been spent. Before reveal it can.
    summary=[]
    for block in (LEFT,RIGHT):
        min_both=5
        min_one=[5,5]
        states=0
        for acts in product(range(4),repeat=5):
            cost=sum(a.bit_count() for a in acts)
            # Native selected-source graph shim only covers at most one
            # moving arc per connected component. A declared interlock
            # withholds entry to the departing blocker's cell on cut 0.
            if cost>3 or acts[0] >> block & 1: continue
            states+=1
            outcomes=[]
            for future in (LEFT,RIGHT):
                q=prepare()
                paid=stage(q,TOP,block,LEFT,0)
                ready=rearm(q,TOP,block,acts)
                # Full late truth + both lawful choices when physically ready.
                outcome=stage(q,TOP-2,future,paid,1,force=1-future,oracle=True)
                assert outcome==(1-future if 1-future in ready else None)
                outcomes.append(outcome is not None)
            if all(outcomes):min_both=min(min_both,cost)
            for f,outcome in enumerate(outcomes):
                if outcome:min_one[f]=min(min_one[f],cost)
        assert min_both==3 and min_one[block]==1 and min_one[1-block]==2
        summary.append((block,states,min_both,min_one))
    return summary

if __name__=='__main__':
    assert all(run(bits)==23 for bits in product((0,1),repeat=N))
    print('16 fixed-board, five-actor native histories; 4 successive payments and side steps.')
    print('First blocked lane / schedules / blind reserve / perfect early costs:',compare())
