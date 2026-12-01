"""One physical/delivery contrast, with genuine nominal and four possible assemblies."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from fractions import Fraction as Q
import json,sys

import compare_triple as strong
import run_maps as maps
import live_relay as relay
import nominal

def stamp(t):return str(float(t))

# All four compositions have the same source ports, public offers and scope
# checks. Vary components, not access, geometry or authorized send choices.
ARMS=(
 ('joined',False,False),('published',True,True),
 ('published_recovery',True,False),('published_coordination',False,True),
)

CASES=(
 ('end-to-end-no-fault',False,1,1,None,True,False,5),
 ('recovery-only',True,1,1,None,True,False,5),
 ('reachability-only',True,0,0,None,True,False,5),
 ('contact-only',True,1,1,25,True,False,5),
 ('compound-no-relay',True,0,0,25,False,False,5),
 ('compound-with-relay',True,0,0,25,True,False,5),
 ('second-change',True,0,1,25,True,False,5),
 ('second-change-stale-ray',True,0,1,25,True,True,5),
 ('return-infeasible',True,1,0,24,True,False,4),
 ('return-feasible-with-slack',True,1,0,24,True,False,5),
)

def tail(root,case,motion_kind,pick,allocate,expected):
    name,broken,there,back,outage,relay_open,stale,return_limit=case
    def run(r,shared,opened,_):
        assert opened and shared('read')==(0,1,3,4)
        w=maps.wire
        assert w(r,'14.25','B','Far','58')=='58'
        p0=None if broken else w(r,'15.5','C','J','52070c010201')
        no_release = broken
        permit=['C','J',p0] if p0 else None
        assert bool(permit) != broken
        n,ray,walk=maps.realized_move('out',there,no_release,permit,motion_kind,7)
        assert n is not None
        t=Q(21+n)
        erasure=outage is not None and t>=outage
        first=custodied=reached=selected=None
        with relay.ledger(root/'surface','B') as sink:
            first=sink('J',w(r,stamp(t),'J','B',relay.FRAME,erasure))
            reached=t if first else None
            if first is None and relay_open:
                # A current local observation, not the hidden model event, goes
                # to either selector. The old-ray arm deliberately limits both.
                local=ray if stale else maps.read(maps.SITE,maps.support[back])
                selected=pick(local,('A','Surface2'),motion_kind)
                if selected:
                    grant=w(r,stamp(t+Q(1,16)),'P',selected,'62')
                    assert grant=='62'
                    with relay.ledger(root/'relay',selected) as hold:
                        custodied=hold('J',w(r,stamp(t+Q(9,8)),'J',selected,
                                    relay.FRAME,not strong.visible(maps.support[back],selected)))
                    if custodied:
                        slot=allocate((stamp(t+Q(17,8)),stamp(t+Q(9,4))),())
                        assert slot and Q(slot)<=31
                        assert sink(selected,w(r,slot,selected,'B',custodied))==relay.FRAME
                        reached=Q(slot)
        nw,_,_=maps.realized_move('return',back,no_release,permit,motion_kind,return_limit)
        if nw is not None: assert w(r,34+nw,'J','Side','59')=='59'
        invalid=any(maps.w.edge(u,v) not in maps.support[back][1]
                    for u,v in zip(walk,walk[1:]))
        result=(n,t,bool(first),selected,bool(custodied),reached,nw,invalid)
        expected.append(result)
        return result
    return run

def score(wire,result):
    n,t,direct,selected,hold,settled,nw,invalid=result
    tx=rx=0
    hits=[]
    for raw,(on_tx,on_rx,data,*_) in wire:
        ti,src,to,msg,*_=raw.split()
        k=len(bytes.fromhex(msg))
        tx+=k*on_tx;rx+=k*on_rx
        if on_rx and to=='B' and msg==relay.FRAME:
            assert bytes.fromhex(msg)==data
            hits.append(Q(ti))
    assert hits==([] if settled is None else [settled])
    return dict(out=n,inspection=str(t),direct=direct,selected=selected,
                custody=hold,settlement=str(settled) if settled is not None else None,
                egress=nw,old_route_invalid=invalid,tx=tx,rx=rx,
                full=settled is not None and settled<=31 and nw is not None)

def main():
    with Popen([sys.executable,'-I',str(relay.ROOT/'cops_relay_actor.py')],
               stdin=PIPE,stdout=PIPE,text=True) as child, TemporaryDirectory() as d:
        def cops(obs,roles,kind):
            print(json.dumps([obs,roles]),file=child.stdin,flush=True)
            return json.loads(child.stdout.readline())
        full=[]
        for case in CASES:
            tabs={}
            outs=[]
            for label,factual_rec,factual_coord in ARMS:
                root=Path(d)/case[0]/label;root.mkdir(parents=True)
                rec='native-rifl' if factual_rec else 'checked'
                route='native-rifl' if factual_coord else 'checked'
                maps.Popen=strong.compared_popen if factual_coord else strong.NATIVE_POPEN
                got=[]
                try:
                    go=tail(root,case,route,cops if factual_coord else relay.decision,
                            strong.schedule.published if factual_coord else strong.schedule.direct,got)
                    if case[1]:
                        y=relay.joined.first.trial(root,True,False,'success','separate',rec,go)
                    else:
                        y=nominal.trial(root,rec,go)
                finally: maps.Popen=strong.NATIVE_POPEN
                assert y[0]==(True,True) and y[1] and len(got)==1 and y[-1]==got[0]
                logs=[p.read_text() for p in root.rglob('native-index.calls')]
                actual=any('recover ok' in p for p in logs) and any('finish ok' in p for p in logs)
                assert actual == (factual_rec and case[1])
                tabs[label]=score(y[-2],y[-1])
                outs.append(y)
            assert all(s==tabs['joined'] for s in tabs.values()),(case,tabs)
            full.append(tabs['joined']['full'])
            print(json.dumps(dict(case=case[0],score=tabs['joined'],
                                  same_native_trace=all(x==outs[0] for x in outs)),
                             sort_keys=True),flush=True)
        assert full==[True,True,True,True,False,True,True,False,False,True],full
        child.stdin.close();assert child.wait(timeout=5)==0

if __name__=='__main__':main()
