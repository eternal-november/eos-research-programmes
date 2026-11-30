"""One temporal checker over the metered warehouse and actual timed brake adapters."""
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from unittest.mock import patch
import sys
import factors as F
import policy_certificate as P

def rejected(k,root,cert,why):
    try:P.verify(k,root,cert)
    except P.Rejected as e:assert str(e)==why,str(e)
    else:raise AssertionError("bad certificate accepted")

def check(k,root):
    cert=P.mint(k,root)
    n=P.verify(k,root,cert)
    assert n>2
    for b,e in cert.items():
        assert k.direct(b,"qualified","local")[0]==e.action
    old=cert[root]
    d=dict(cert);d[root]=replace(old,children=old.children[:-1])
    rejected(k,root,d,"lost or invented child cell")
    d[root]=P.Entry("done",(),())
    rejected(k,root,d,"unpaid or illegal terminal")
    # An apparently compatible compressed table across an observation
    # is wrong if it detaches old-source history from its own successor.
    for b,e in cert.items():
        if len(b)>1 and e.bags:
            rows=e.bags[0].rows;nms=e.bags[0].names
            bad=(F.project(nms,rows,("source","view")),e.bags[1])
            t=F.Tree(bad,[(0,1)])
            if t.reduce()[0]>len(rows):
                d=dict(cert);d[b]=replace(e,bags=bad)
                rejected(k,root,d,"lost or invented source edges")
                break
    else:raise AssertionError("no discriminating edge loss found")
    return cert,n

def warehouse():
    import round_trip as rt
    import route
    import two_relays as rr
    import consume_warehouse as wh
    scope=rt.family(True,False,False)
    with patch.object(route,'readout',rt.predict),patch.object(rr,'offer',rt.quote):
        k,i=route.bind(5,False)
        start=frozenset(route.State(1,w) for w in scope)
        cert,n=check(k,start)
        touches=P.enforce(k,cert)
        with patch.object(wh,'bind',lambda cap,local:(k,i)),TemporaryDirectory() as d:
            for j,(w,v) in enumerate(product(scope,(False,True))):
                r=Path(d)/str(j);r.mkdir()
                assert rr.trial(r,w,scope,5,False,v)==4
        assert touches==set(cert)
    # Physical sharing changes the admitted successors and terminal old duty.
    with patch.object(route,'readout',rt.predict):
        neg,_=route.bind(5,False)
        s=frozenset(route.State(1,w) for w in rt.family(False,False,False))
        assert not neg.make("local","qualified")(s)
        rejected(neg,s,cert,"omitted cell")
    print(f"Warehouse: {n} complete checked policy cells consumed by all corresponding native runs.")

def brakes():
    import shape_bind as s
    import verify_cut as vc
    import edge
    checked={}
    for forced in (False,True):
        worlds=s.family(force=forced)
        start=frozenset(s.Node(w) for w in worlds)
        k=s.bind(True)
        c,n=check(k,start)
        checked[forced]=(k,c,n)
    # Same qualified actual local cut transaction, but the observation
    # guard is checked against the external frozen certificate as used.
    original=edge.bind
    def audited(flag):
        k=original(flag)
        before=k.make
        def make(mode,grade,*args,**kw):
            fn=before(mode,grade,*args,**kw)
            def dispatch(b):
                acts=fn(b) # the installed controller decides first
                witnesses=[i for i,(_,c,_) in checked.items() if b in c]
                assert len(witnesses)==1
                witness=witnesses[0]
                assert acts and acts[0]==checked[witness][1][b].action
                hits[witness].add(b)
                return acts
            return dispatch
        k.make=make
        return k
    hits={False:set(),True:set()}
    with patch.object(edge,'bind',audited):
        vc.main()
    # Existing native timed harness exercises selected brake histories only;
    # the certificate independently checks all admitted modeled cells.
    n=sum(q[2] for q in checked.values())
    assert all(hits.values()) and all(hits[i]<=set(checked[i][1]) for i in checked)
    # Same current plant and exact historical first pulse still do
    # not determine the source image of the next paid command.
    got=[]
    with TemporaryDirectory() as root:
        for lose in (0,1):
            p=Path(root)/str(lose)
            assert s.plant(p,"start")=="ready"
            assert s.plant(p,"apply",0,0,1,0,"direct")==[0,1,1,1]
            view=s.plant(p,"observe")
            assert s.plant(p,"replace",1,3)=="replaced"
            got.append((view,s.plant(p,"apply",1,1,-1,lose,"direct")))
    assert got==[([1,0,0,1],[0,0,2,2]),([1,0,0,1],[0,1,3,2])]
    # A projected child equality check cannot count predecessor witnesses.
    e={(0,"same","x"),(1,"same","x")}
    assert len(e)==len({"x","y"})
    assert {r[2] for r in e}!={"x","y"}
    wider=s.family(force=True,capture=False)
    k=s.bind(True)
    assert not k.make("local","qualified")(frozenset(s.Node(w) for w in wider))
    print("Same native first-pulse view can have a different next physical successor.")
    print(f"Brake: {n} complete modeled cells; executed nominal/faulted terminal paths use the checked choices.")

if __name__=="__main__":
    if sys.argv[1]=="warehouse":warehouse()
    else:brakes()
