from layout_relocation import *

graph_law = cache(graph_law)
def family_solve(cut,end,H,full=False):
    # H identifies admissible source states, not an input identifying the actual one.
    @cache
    def dock(k,may):return F if may and F in adj(k,B) else B
    @cache
    def sensed(k,stage,p):return tuple(q for q in adj(k,p) if not stage or edge(p,q) not in graph_law(k,True))
    @cache
    def sense(H,stage,p):
        out={}
        for r in H:out.setdefault((sensed(r[0],stage,p),r if full else None),[]).append(r)
        return tuple(tuple(x) for x in out.values())
    @cache
    def state(t,p,H,stage):
        if stage and p==A:return ()
        if t>=(end if stage else cut):return None
        # Qualified confirmation distinguishes binding from provably no effect: first ACK may change what movement
        # is possible rather than merely settle the report.
        if not stage and p!=A:
            ok=tuple(r for r in H if visible(r[0],p,dock(*r),True))
            no=tuple(r for r in H if r not in ok)
            if ok:
                up=cont(t+1,p,ok,True)
                down=cont(t+1,p,no,False) if no else ()
                if up is not None and down is not None:return (("try",p,t,up,down),)
        allow=set.intersection(*(set(sensed(k,stage,p))-{dock(k,may)} for k,may in H))
        for q in sorted(allow|{p}):
            z=cont(t+1,q,H,stage)
            if z is not None:return (("walk",q,t,z),)
        return None
    @cache
    def cont(t,p,H,stage):
        fibers=sense(H,stage,p)
        z=[state(t,p,F,stage) for F in fibers]
        if any(q is None for q in z):return None
        return z[0] if len(z)==1 else (("by_local_map",p,t,tuple((sensed(F[0][0],stage,p) if not full else F[0],a) for F,a in zip(fibers,z))),)
    return cont(0,A,H,False)

def main():
    assert len(MAZES)==4
    for ids,pins in [((0,1,2),((9,31),(8,31))),((0,1,2,3),((19,37),(19,37)))]:
        H=tuple((i,True) for i in ids)
        for oracle,(c,e) in zip((False,True),pins):
            assert family_solve(c,e,H,oracle) is not None
            assert family_solve(c-1,85,H,oracle) is None
            assert family_solve(c,e-1,H,oracle) is None
        print(ids,"local / oracle",pins)
    hs=((2,False),(2,True))
    assert family_solve(7,13,hs) is None and family_solve(8,14,hs) is not None
    assert family_solve(7,85,hs) is None and family_solve(8,13,hs) is None
    assert family_solve(7,13,hs,True) is not None
    print("same layout with two private receiver positions: local 8/14; qualified endpoint 7/13")
if __name__=="__main__":main()
