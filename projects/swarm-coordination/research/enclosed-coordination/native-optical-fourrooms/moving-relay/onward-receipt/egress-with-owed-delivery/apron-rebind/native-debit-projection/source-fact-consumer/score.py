"""Source-fact consumer for the pinned development mission. No world, controller,
distance, receive-load flags or precomputed terminal success are arguments."""
from collections import defaultdict
from dataclasses import dataclass

@dataclass(frozen=True)
class Score:
    inspection: bool
    custody: bool
    delivery: str
    egress: bool
    side: bool
    gauges: tuple
    higher_notice: bool
    offered: bool
    departure_bytes: int

def score(events):
    # Source cuts are 1/32 second, with an inclusive rolling age of 32.
    assert events and events[-1][1]=="seal" and sum(e[1]=="seal" for e in events)==1
    assert all(a[0]<=b[0] for a,b in zip(events,events[1:]))
    cap=6
    deadline=32*(1+2*41)
    account=defaultdict(list)
    held=False; result=None; upload=None; pickup=None; side=False; offer=None
    gauges={}; berth={}; grant=(1,"Far",(6,6),0); gauge_dispatched=False;
    total=0
    for t,kind,*data in events:
        assert isinstance(t,int) and 0<=t<=deadline
        def charge(role,actor,n):
            h=account[role,actor]
            assert sum(b for q,b in h if q>=t-32)+n<=cap
            h.append((t,n))

        if kind=="inspect":
            p,v=data
            assert result is None and p==(6,2) and v=="4952"
            result=v
        elif kind=="custody":
            (v,)=data
            assert pickup==t-1 and v==result and not held
            held=True
        elif kind=="rebind":
            x,name=data
            assert held and grant[0]==1 and name=="Surface2" and x in ((5,6),(7,6))
            grant=(2,name,x,1)
        elif kind=="sample":
            x,v=data
            assert x in ((5,6),(7,6)) and x not in gauges and isinstance(v,str) and len(v)==150
            gauges[x]=t
        elif kind=="offer":
            epoch,name,pos,phase,encoded=data
            assert held and result==encoded and offer is None
            assert (epoch,name,pos,phase)==grant
            if epoch==2:assert pos in gauges and gauges[pos]<t
            offer=(t,name,encoded)
        elif kind=="radio":
            a,b,p,sent,received=data
            assert sent in (0,1) and received in (0,1) and not (received and not sent)
            n=len(bytes.fromhex(p))
            assert n>0
            if sent:
                charge("send",a,n);total+=n
            if received:charge("receive",b,n)
            if (a,b,p)==("Side","Far","73696465") and received:
                side=True
            if (a,b)==("P","Private"):
                assert result==p
                if received:pickup=t
            if a=="B" and p=="47":
                assert grant[0]==2 and b==grant[1] and grant[2] in gauges and not gauge_dispatched
                gauge_dispatched=bool(received)
            if a=="C" and p=="4952":
                assert upload is None and offer==(t,b,p) and result==p
                if grant[0]==2:assert gauge_dispatched
                upload=(t,bool(received))
        elif kind=="return":
            a,x=data
            assert a in ("A","B") and a not in berth
            assert x==({"A":(2,2),"B":(6,6)}[a])
            berth[a]=t
        elif kind=="seal":
            assert not data
        else:
            raise AssertionError(kind)
    delivered=upload is not None and upload[1]
    assert offer is None or upload is not None
    return Score(result is not None,held,"on-time" if delivered else "owed",
                 berth.keys()=={"A","B"},side,tuple(sorted(gauges)),gauge_dispatched,
                 offer is not None,total)

def adversaries(source,v):
    def rejects(events):
        try: score(events)
        except AssertionError: return
        raise AssertionError("mutated source accepted")
    assert score([e for e in source if e[1]!="return"]).egress is False
    rejects([e for e in source if e[1]!="seal"])
    for i,e in enumerate(source):
        if e[1]=="offer":
            rejects(source[:i]+[(*e[:2],9,*e[3:])]+source[i+1:])
        elif e[1]=="custody":
            rejects(source[:i]+[(e[0],e[1],"0000")]+source[i+1:])
        elif e[1]=="radio" and e[2]=="C" and e[4]=="4952":
            clipped=source[:i]+[(*e[:-1],0)]+source[i+1:]
            q=score(clipped)
            assert q.delivery=="owed" and q.departure_bytes==v.departure_bytes
            assert q.egress and q.custody

def decode(line):
    import json
    pos_index={"inspect":2,"sample":2,"offer":4,"rebind":2,"return":3}
    events=[]
    for row in json.loads(line):
        assert isinstance(row,list) and len(row)>=2
        n=pos_index.get(row[1])
        if n is not None:
            p=row[n]
            assert isinstance(p,list) and len(p)==2 and all(type(x) is int for x in p)
            row[n]=tuple(p)
        events.append(tuple(row))
    return events

if __name__=="__main__":
    import sys
    from collections import Counter
    out=Counter()
    for line in open(sys.argv[1]):
        v=score(decode(line))
        assert v.inspection and v.custody and v.egress and v.side and v.offered
        assert v.gauges==((5,6),(7,6)) and v.departure_bytes>0
        out[v.delivery]+=1
    assert out=={"on-time":144,"owed":144}
    print("Separate trace replay: 144 exact on-time deliveries; 144 still owed")
