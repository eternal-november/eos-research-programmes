"""Finite ranked supplier schedule at a common qualified source cut."""
from itertools import product

# rank, direction, inclusive start, exclusive end. Missing ranks retained
# as absent in the fixed prefix universe; do not confuse known absence with
# a snapshot whose membership coverage has lapsed.
SCHEDULES=(
 ((1,1,0,5),(2,2,0,5)),
 ((0,2,2,5),(1,1,0,5),(2,2,0,5)),
 ((1,1,0,2),(2,2,0,5)),
)

def winner(rows,t):
    return next((r for r in rows if r[2]<=t<r[3]),None)

def expire(rows,t):
    new=[]
    here=winner(rows,t)
    for row in rows:
        if row==here:
            new.append(row[3]); break
        if row[2]>t:new.append(row[2])
    return min(new,default=None)

def check(rows,lo,hi):
    assert lo<=hi
    t=expire(rows,lo)
    if t is not None and hi>=t:return ("uncertain",None)
    return ("qualified",winner(rows,lo))

def direct(rows,lo,hi):
    choices={winner(rows,t) for t in range(lo,hi+1)}
    return ("qualified",choices.pop()) if len(choices)==1 else ("uncertain",None)

def critical_count():
    r=range(6);opts=[(s,e) for s in r for e in r if s<e]+[None]
    count=0
    for w in product(opts,repeat=3):
        rows=tuple((i,abs(i-1)+1,*val) for i,val in enumerate(w) if val is not None)
        for lo in r:
            b=expire(rows,lo)
            future=next((t for t in range(lo+1,8) if winner(rows,t)!=winner(rows,lo)),None)
            assert b==future
            for hi in range(lo,8):
                assert check(rows,lo,hi)==direct(rows,lo,hi)
                count+=1
    return count

def read(card,refresh,lo,hi,method):
    # Native delivery callback supplies bytes. A separately qualified upper
    # source clock cut and monotone provenance are premises at the receiver.
    choose=direct if method=="direct" else check
    if refresh!="-":
        assert len(refresh)==3 and refresh[0]=="F"
        sid,t=map(int,refresh[1:])
        if hi<t:return ("inconsistent_clock",None)
        # This exact positive observation is qualified through the sampled
        # service slot, not every future slot. Causality proves lo>=t only.
        if hi>t:return ("past_refresh_slot",None)
        return choose(SCHEDULES[sid],max(lo,t),hi)
    if card=="-":return ("missing",None)
    assert len(card)==3 and card[0]=="E"
    sid,seal=map(int,card[1:])
    if hi>=seal:return ("unsealed_range",None)
    return choose(SCHEDULES[sid],lo,hi)
