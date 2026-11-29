"""Exact reserve profile for a fixed chronological set of leads/settlements."""
from itertools import product

def need(gains,events):
    opened=set();cash=0;holds=0;peak=0
    for tag,j in events:
        g=gains[j]
        if tag=='o':
            assert j not in opened
            opened.add(j)
            holds+=max(-g,0)
        else:
            assert tag=='s' and j in opened
            opened.remove(j)
            holds-=max(-g,0)
            cash+=g
        peak=max(peak,holds-cash)
    assert not opened
    return peak

def brute(gains,events,R):
    free=R;locks={}
    for tag,j in events:
        g=gains[j]
        if tag=='o':
            take=max(-g,0)
            if take>free:return False
            free-=take;locks[j]=take
        else:free+=locks.pop(j)+g
    return True

F={
 "early-gain":(('o',0),('s',0),('o',1),('s',1)),
 "early-open":(('o',0),('o',1),('s',0),('s',1)),
 "early-deficit":(('o',1),('s',1),('o',0),('s',0)),
}
def main():
    assert [need((1,-1),z) for z in F.values()]==[0,1,1]
    assert max(need(x,F['early-open']) for x in ((1,-1),(-1,1)))==1
    assert max(need(x,F['early-open']) for x in product((1,-1),repeat=2))==2
    n=0
    for g in product(range(-4,5),repeat=2):
        for z in F.values():
            for r in range(10):
                assert (need(g,z)<=r)==brute(g,z,r)
                n+=1
    print(n,"cash-state vs exact outstanding-reserve profile checks")
if __name__=='__main__':main()
