"""Cave use/read interval injected into the original physical and broker adapter."""
from fractions import Fraction as Q
from scope_source import plant
LOG=[]

def factory(a,mode):
    """All four existing motion/recovery arms get the same actual source law."""
    def tail(root,case,motion_kind,pick,allocate,expected):
        name,broken,there,back,outage,relay_open,stale,return_limit=case
        assert broken and relay_open and not stale and outage is not None
        def run(r,shared,opened,_):
            assert opened and shared('read')==(0,1,3,4)
            wire=a.maps.wire
            assert wire(r,'14.25','B','Far','58')=='58'
            n,ray,walk=a.maps.realized_move('out',there,True,None,motion_kind,7)
            assert n is not None
            t=Q(21+n)
            assert t>=outage
            stamp=lambda t:str(float(t))
            cap=t+(Q(3,4) if mode=='no-right' else Q(3,2))
            hold=t+(Q(3,4) if mode=='short' else Q(9,8))
            custodied=reached=selected=None
            with a.relay.ledger(root/'surface','B') as sink, plant(root/'contact-source',back,cap) as source:
                assert sink('J',wire(r,stamp(t),'J','B',a.relay.FRAME,True)) is None
                captured=source('read',t)
                local=a.maps.read(a.maps.SITE,a.maps.support[captured])
                until=None
                if mode not in ('none','unguarded'):
                    identity,until=source('lease',t,hold)
                    assert identity==captured
                if (until is not None and Q(until)>=t+Q(9,8)) or mode=='unguarded':
                    selected=pick(local,('A','Surface2'),motion_kind)
                    assert selected
                    receipt=wire(r,stamp(t+Q(1,16)),'P',selected,'62')
                    assert receipt=='62'
                changed=source('replace',t+Q(1,2),1-captured)
                assert (changed=='defer')==(mode in ('held','short'))
                protected=source('read',t+Q(9,8))
                if selected:
                    # Which site can hear the report at actual use comes
                    # from the physical source, not the historical read.
                    with a.relay.ledger(root/'relay',selected) as take:
                        frame=wire(r,stamp(t+Q(9,8)),'J',selected,a.relay.FRAME,
                             not a.strong.visible(a.maps.support[protected],selected))
                        custodied=take('J',frame)
                effective_return=source('read',t+Q(5,4))
                assert effective_return==1-back
                LOG.append(source('audit'))
                if custodied:
                    slot=allocate((stamp(t+Q(17,8)),stamp(t+Q(9,4))),())
                    assert slot and Q(slot)<=31
                    assert sink(selected,wire(r,slot,selected,'B',custodied))==a.relay.FRAME
                    reached=Q(slot)
            nw,_,_=a.maps.realized_move('return',effective_return,True,None,motion_kind,return_limit)
            if nw is not None:assert wire(r,34+nw,'J','Side','59')=='59'
            invalid=any(a.maps.w.edge(u,v) not in a.maps.support[effective_return][1]
                        for u,v in zip(walk,walk[1:]))
            result=(n,t,False,selected,bool(custodied),reached,nw,invalid)
            assert bool(reached)==(mode=='held')
            expected.append(result)
            return result
        return run
    return tail
