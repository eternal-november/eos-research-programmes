"""Scoped published blocking action vs explicit qualified no-effect continuation."""
from frozen_family import *
from local_family_reference import reference

H=((2,False),(2,True))
def qualified_barrier(c,e,H=H,timeout_release=False):
    # Implements only the cited sequential communication/transition contract.
    # Its route search may use arbitrary safe local movement before a send.
    @cache
    def dock(h):return F if h[1] and F in adj(h[0],B) else B
    @cache
    def local(h,p,post):
        return set(adj(h[0],p))-{dock(h)}-(set(q for q in adj(h[0],p) if edge(q,p) in graph_law(h[0],True)) if post else set())
    @cache
    def visit(t,p,ids,bound):
        if bound and p==A:return True
        if t>=(e if bound else c):return False
        if not bound and p!=A:
            accepts=tuple(h for h in ids if visible(h[0],p,dock(h),True))
            remaining=tuple(h for h in ids if h not in accepts)
            if accepts and (not remaining or timeout_release and visit(t+1,p,remaining,False)):
                if visit(t+1,p,accepts,True):return True
        return any(visit(t+1,q,ids,bound) for q in set.intersection(*(local(h,p,bound) for h in ids))|{p})
    assert len({h[0] for h in H})==1 # each scope check is on one already-known map
    return visit(0,A,H,False)

def observed_retries(actual):
    k,may=actual
    bb=F if may else B
    q=(2,1)
    rb=Radio(1)
    try:
        assert rb.send(".125","A","J",b"Q")[2]==b"Q"
        assert rb.send("1.125","Side","Far",b"G")[2]==b"G"
        approach=route(k,A,q,bb,())
        assert len(approach)==4
        assert all(not block(p,r,MAZES[k].boxes,R) for p,r in zip(approach,approach[1:]))
        receipts=[]
        for t in range(3,8):
            ok=visible(k,q,bb,True)
            got=rb.send(str(t+2.125),"J","B",b"Q",not ok)[2]
            receipts.append(got is not None)
            if got:
                assert rb.send(str(t+2.5),"B","J",b"K")[2]==b"K"
                return t+1,t+1+bfs(k,A,bb,graph_law(k,True))[q],tuple(receipts)
        return None,None,tuple(receipts)
    finally:rb.close()

if __name__=="__main__":
    refs=0
    for sub in (H,H[:1],H[1:]):
        for c,e in product((4,5,7,8,10,18),(7,12,13,14,24,37)):
            assert qualified_barrier(c,e,sub,True)==reference(sub,c,e)
            refs+=1
    assert not qualified_barrier(8,14)
    assert not qualified_barrier(18,37)
    assert qualified_barrier(8,14,timeout_release=True)
    assert all(qualified_barrier(7,13,(h,)) for h in H)
    assert observed_retries(H[0])==(None,None,(False,)*5)
    assert observed_retries(H[1])==(4,7,(True,))
    pic=compile_image(H,8,14,"barrier-reference")
    assert pic
    for h in H:assert play(H,h,8,14,pic) is not None
    print(refs,"matched control queries when certified no effect can discharge a scheduled gate")
    print("strict blocking cannot guarantee the private pair; early qualification or authorized no-effect continuation can")
    print("four native schedules, same report and resources; the original diagnostic survives")
