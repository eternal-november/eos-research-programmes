"""Separate fixed causal proof transport from complete trace comparison."""
from functools import lru_cache
from capture import BANKS,case

def relation(new,old):
    @lru_cache(None)
    def works(u,v):
        return all(any(label==key and works(dst,target) for key,target in old[v])
                   for label,dst in new[u])
    return works

def pathwise(new,old):
    @lru_cache(None)
    def works(u,V):
        if not V:return False
        return all(works(dst,frozenset(t for v in V for k,t in old[v] if k==a))
                   for a,dst in new[u])
    return works

def main():
    # Physical moves, acquisitions, receipt account, named debt and all
    # native charges are actual trace fields, not hidden in an old label.
    old_positive={a:case(a,None,a,True,True) for a in BANKS}
    new_positive={a:case(a,None,None,True,True) for a in BANKS}
    assert old_positive==new_positive
    assert old_positive["J"][:4]==old_positive["Far"][:4]
    prefix=new_positive["J"][:4]
    suffix=lambda u:u[4]
    assert suffix(new_positive["J"])!=suffix(new_positive["Far"])
    old={"start":tuple((prefix,b) for b in BANKS),"done":()}
    for b in BANKS:old[b]=((suffix(old_positive[b]),"done"),)
    new={"start":((prefix,"ready"),),"ready":tuple((suffix(new_positive[b]),"done") for b in BANKS),"done":()}
    assert not relation(new,old)("start","start")
    assert pathwise(new,old)("start",frozenset(("start",)))
    print("both later qualifications preserve the exact native trace against a matched old witness")
    print("no fixed causal old witness survives both pending authorizations")
    # If one bank had to be named at the earlier cut, its real run under
    # the opposite late authorization fails (without erasing other duties).
    for b in BANKS:
        other=next(x for x in BANKS if x!=b)
        blocked=case(other,None,b,True,True)
        assert blocked[:4]==prefix and blocked[4][-1]==0
        assert not pathwise(new,old)("ready",frozenset((b,)))
        # Separately: the legitimately nominated account missed ORIGINAL,
        # but its identical byte from the later act reached it.
        incomplete=case(b,b,None,True,True)
        assert incomplete[4][-1]==0
        assert set(x[1] for x in incomplete[-1] if x[2]==b)=={3}
    print("exclusive early nomination and wrong-occurrence readback fail without re-spending the independent packet")

if __name__=="__main__":main()
