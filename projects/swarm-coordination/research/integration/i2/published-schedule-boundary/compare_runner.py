"""Drive the actual held-in cave fixture; compare the observed slot projection."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sqlite3,sys
from tempfile import TemporaryDirectory
from model_capture import comparison,finite,from_source
src=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(src/'maze'))
from endpoint_authority import Port,H,play,compile_image

class TracePort(Port):
    def halt(self,r,p,b,t,cust,db,a):
        ok=super().halt(r,p,b,t,cust,db,a)
        if ok:self.capture=tuple(r.tape)
        return ok

def raw_edges(trace,paired):
    out=[]
    for request,_ in trace:
        t,u,v,encoded,loss,dst=request.split()
        # Use the known offered contact slots, not a schedule
        # reverse-engineered from observed successful packets.
        if (u,v) in (("J","P"),("C","P")) or (not paired and (u,v) in (("P","A"),("C","A"))):
            assert dst==v and loss=="0"
            out.append((u,v,Q(t)))
    return out

def main():
    code=from_source(sys.argv[1])
    img=compile_image(H,8,14,"matched-contact-constraint-projection")
    settings=(("paired-first","fresh",False),("paired-last","fresh",False),
              ("split","fresh",False),("split","aged",False),("split","epoch-exact",False),
              ("split","crowded",False),("split","old",False),("split","fresh",True))
    bad_transport=bad_effect=0;n=0
    with TemporaryDirectory() as d:
        for i,(h,(mode,notice,revoked)) in enumerate(product(H,settings)):
            p=TracePort(Path(d)/f"{i}.db",mode,notice,True,revoked)
            play(H,h,8,14,img,p);p.check()
            paired=mode!="split"
            E=raw_edges(p.capture,paired)
            # In a crowded branch P still emits its actual receipt even
            # if A's receive gate refuses it. A missing delivery must
            # not delete an offered contact from the input.
            assert len(E)==(2 if paired else 3)
            where="P" if paired else "A"
            pure,wrapped=[comparison(code,E,where,w) for w in (False,True)]
            assert (pure is not None)==finite(E,where,False)
            assert (wrapped is not None)==finite(E,where,True)
            assert pure is not None
            received=[]
            for req,got in p.capture:
                t,u,v,m,*_=req.split()
                if got[2] is not None and (u,v,Q(t)) in E and v==where:
                    received.append((u,v,int(m,16)))
            actual=len(received)==2
            assert actual==(wrapped is not None)
            if not actual:bad_transport+=1
            if actual:
                with sqlite3.connect(p.actor) as c:
                    q=c.execute("select count(*) from survey_close").fetchone()[0]
                assert bool(q)==(notice!="old" and not revoked)
                bad_effect+=int(not q)
            n+=1
    # Source generator's original zero physical latency for local
    # knowledge, after separate contact events. Colliding event slot
    # control checks the original per-agent nonconcurrency rows.
    equal=(("C","P",Q(20)),("J","P",Q(20)))
    assert comparison(code,equal,"P",False) is None and not finite(equal,"P",False)
    print(n,"joined cave schedules; pinned NASA model setup re-evaluated through alternate solver")
    print("transport-only omits",bad_transport,"rolling-window misses; with receiver budget it agrees on every schedule")
    print(bad_effect,"actual delivered pairs still lack current effect authority, outside this scheduling model")
if __name__=='__main__':main()
