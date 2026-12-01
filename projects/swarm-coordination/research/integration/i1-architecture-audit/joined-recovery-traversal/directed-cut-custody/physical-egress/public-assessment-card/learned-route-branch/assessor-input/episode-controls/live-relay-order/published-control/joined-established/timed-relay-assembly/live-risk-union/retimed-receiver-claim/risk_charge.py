"""The risk-admissible slot must also be licensed by the live older traffic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from subprocess import Popen,PIPE
import sys
from tempfile import TemporaryDirectory
import live_relay as relay
from live_relay_actor import visible
from compare_cops_live import compared_popen,NATIVE_POPEN
import run_maps
from risk_at_relay import old_fail,formula,joined_event,direct
import relay_slot_solver as native

CHARGE=6
POSSIBLE=('E','L')
ARRIVE={'early':Q(17,16),'busy':Q(19,16)}
SLOTS={'E':Q(17,8),'L':Q(9,4)}
def stamp(t):return str(float(t))

def fold(recognized,book,base):
    law=(recognized,) if recognized else POSSIBLE
    # No observer guesses which earlier receive ran when the schedule
    # proof was lost. Use the intersection, not a MAP estimate.
    cases=(book,) if book else ('early','busy')
    for key,d in SLOTS.items():
        if all(formula(Q(key=='E'),l,'old')<=Q(1,2) for l in law) and all(
                   CHARGE+int(Q(0)<=d-ARRIVE[x]<=1)<=6 for x in cases):
            return key,stamp(base+d)
    return None,None

def whole(recognized,book,base):
    law=(recognized,) if recognized else POSSIBLE
    maybe=(book,) if book else ('early','busy')
    rows={(l,z,a):(int(z!=(0 if a=='E' else 1)),joined_event(l,z,a))
          for l,z,a in product(POSSIBLE,(0,1),SLOTS)}
    eligible={}
    for k,t in SLOTS.items():
        if max(direct(Q(k=='E'),l,'old',rows) for l in law)>Q(1,2):
            continue
        slot=stamp(base+t)
        if all(native.published((slot,),((stamp(base+ARRIVE[b]),1),))==slot for b in maybe):
            eligible[slot]=k
    if not eligible:return None,None
    first=min(eligible,key=Q)
    return eligible[first],first

def phase(root,case,pick,plan):
    law,z,readiness,booking=case
    def turn(r,shared,opened,kind):
        assert opened and shared('read')==(0,1,3,4)
        w=relay.wire;F=relay.FRAME
        assert w(r,'14.25','B','Far','58')=='58'
        old=w(r,'15.125','Q','Far','45',old_fail(law,z))
        assert (old is None)==old_fail(law,z)
        distance,_,_=relay.realized_move('out',0,True,None,kind,7)
        assert distance==5
        n=Q(21+distance)
        assert w(r,stamp(n),'J','B',F,True) is None
        obs=relay.read(relay.SITE,relay.support[1])
        name=pick(obs,('A','Surface2'),kind)
        assert name and visible(relay.support[1],name)

        # Q owns the already owed byte. Only an actual earlier permission
        # can move it, and Q independently reports the plan to the relay.
        can=False
        if readiness in ('early','lost'):
            can=w(r,stamp(n+Q(1,32)),'P','Q','52',readiness=='lost')=='52'
        target=w(r,stamp(n+Q(1,16)),'P',name,{'E':'65','L':'6c'}[law],
                 booking=='lost-law')
        got=w(r,stamp(n+Q(3,32)),'P',name,'54')
        assert got=='54'
        route='early' if can else 'busy'
        b=w(r,stamp(n+Q(7,64)),'Q',name,{'early':'31','busy':'32'}[route],
            booking=='lost-book')
        if route=='early':
            assert w(r,stamp(n+ARRIVE[route]),'Q','B','44')=='44'
        with relay.ledger(root/'local',name) as take:
            received=take('J',w(r,stamp(n+Q(9,8)),'J',name,F))
        assert received==F
        if route=='busy':
            assert w(r,stamp(n+ARRIVE[route]),'Q','B','44')=='44'
        if readiness=='late':
            assert w(r,stamp(n+Q(5,4)),'P','Q','52')=='52'
        notation={None:None,'65':'E','6c':'L'}[target]
        recorded={None:None,'31':'early','32':'busy'}[b]
        cut,t=plan(notation,recorded,n)
        delivered=False
        if cut:
            with relay.ledger(root/'sink','B') as sink:
                delivered=sink(name,w(r,t,name,'B',received,z!=(0 if cut=='E' else 1)))==F
        ret,_,_=relay.realized_move('return',1,True,None,kind,5)
        assert ret==3 and w(r,'37','J','Side','59')=='59'
        if cut:assert ((old is None) or not delivered)==bool(joined_event(law,z,cut))
        return (notation,recorded,route,cut,t,delivered,bool(old is None or not delivered),ret)
    return turn

def main():
    menu=(('early','live'),('late','live'),('lost','live'),
          ('early','lost-book'),('early','lost-law'))
    counts=Counter()
    with Popen([sys.executable,'-I',str(relay.ROOT/'cops_relay_actor.py')],
               stdin=PIPE,stdout=PIPE,text=True) as child:
        def cops(obs,roles,kind):
            print(json.dumps([obs,roles]),file=child.stdin,flush=True)
            return json.loads(child.stdout.readline())
        for l,z,(a,b) in product(POSSIBLE,(0,1),menu):
            case=l,z,a,b
            with TemporaryDirectory() as tmp:
                vals=[]
                for kind in ('checked','native-rifl'):
                    root=Path(tmp)/kind;root.mkdir()
                    run_maps.Popen=NATIVE_POPEN if kind=='checked' else compared_popen
                    try:
                        vals.append(relay.joined.first.trial(root,True,False,'success','separate',kind,
                                   phase(root,case,relay.decision if kind=='checked' else cops,
                                         fold if kind=='checked' else whole)))
                    finally:run_maps.Popen=NATIVE_POPEN
                assert vals[0]==vals[1],(case,vals)
                assert vals[0][0]==(True,True)
                logs=[p.read_text() for p in(Path(tmp)/'native-rifl').rglob('native-index.calls')]
                assert any('recover ok' in s for s in logs) and any('finish ok' in s for s in logs)
            ob=vals[0][-1]
            modal=l if b!='lost-law' and (l=='L' or a=='early' and b=='live') else None
            assert ob[3]==modal
            counts['pairs']+=1
            counts['admitted']+=bool(modal)
            counts['settled']+=ob[5]
            if modal=='E':assert ob[4]=='28.125';counts['earlier-retime']+=1
            print(json.dumps([case,ob]),flush=True)
        child.stdin.close();assert child.wait(timeout=5)==0
    assert counts==Counter({'pairs':20,'admitted':10,'settled':5,'earlier-retime':2})
    print(json.dumps(dict(sorted(counts.items()))))
if __name__=='__main__':main()
