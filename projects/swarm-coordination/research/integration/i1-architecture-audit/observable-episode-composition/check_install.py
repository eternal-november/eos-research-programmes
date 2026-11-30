from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from dataclasses import replace
from itertools import product
import hashlib,json,sys
from subprocess import Popen,PIPE
from contextlib import contextmanager
from shutil import copyfile
from episode import Cursor,close,split,Reject,serialized
import policy_certificate as P

R=Path(__file__).resolve().parent
SCOPE=hashlib.sha256((R.parent/"INPUTS.tsv").read_bytes()).hexdigest()

def refused(fn,msg):
    try:fn()
    except Reject as e:assert str(e)==msg,str(e)
    else:raise AssertionError("unqualified episode was installed")

def compile_check(k,root,cut,tag):
    p,q=split(k,root,cut,P.mint)
    assert len(q)>=2
    scope=SCOPE+":"+tag
    a=close(k,root,p,cut,q,P.verify,scope)
    # Registry order has no effect on installed bytes.
    z=close(k,root,p,cut,dict(reversed(list(q.items()))),P.verify,scope)
    assert a==z
    def deny(t,label):
        refused(lambda:close(k,root,p,cut,t,P.verify,scope),label)
    u,v,*_=q
    # Each suffix is locally checked; a swapped or omitted certificate may
    # not be inserted under a different observed successor.
    packed=dict(q);del packed[u]
    deny(packed,"no suffix for exact reachable cell")
    packed[v|u]=P.mint(k,v)  # still a valid continuation for v alone
    deny(packed,"no suffix for exact reachable cell")
    packed=dict(q);packed[u]=packed[v] # wrong root despite exact lookup key
    try:close(k,root,p,cut,packed,P.verify,scope)
    except P.Rejected as e:assert str(e)=="omitted cell"
    else:raise AssertionError("valid proof for wrong episode was accepted")
    # Compare installed path to typed factored direct search at every
    # selected reachable choice, retaining witness cells only offline.
    from episode import cells
    def follow(i,b):
        node=a.nodes[i]
        assert node.action in k.direct(b,"qualified","local")
        if node.action=="done":return
        c=cells(k,b,node.action)
        assert set(c)==dict(node.next).keys()
        for x,j in node.next:follow(j,c[x])
    follow(0,root)
    refused(lambda:Cursor(replace(a,scope=scope+"/other"),a.digest),"wrong certified image")
    def forge(c):
        c.action(a.nodes[0].cut)
        refused(lambda:c.action(a.nodes[0].cut),"already dispatched at this cut")
        refused(lambda:c.cross(a.nodes[0].cut,None),"outcome from wrong cut")
        refused(lambda:c.cross(a.nodes[0].cut+1,"not a qualified observation"),"unqualified observation for current cut")
    blob=serialized(a.scope,a.nodes)
    forge(Cursor.load(blob,a.digest))
    refused(lambda:Cursor.load(blob+b" ",a.digest),"wrong certified image")
    return a

@contextmanager
def dispatch(a):
    # The application subprocess gets the closed image and source events
    # only; no pinned source, authority simulator or proof module is copied.
    with TemporaryDirectory() as tmp:
        p=Path(tmp)
        for n in ("episode.py","serve_image.py"):
            copyfile(R.parent/n,p/n)
        with Popen([sys.executable,"-B","serve_image.py"],cwd=p,env={},
                   stdin=PIPE,stdout=PIPE,text=True,bufsize=1) as worker:
            def request(row):
                worker.stdin.write(json.dumps(row)+"\n");worker.stdin.flush()
                return json.loads(worker.stdout.readline())
            assert request([serialized(a.scope,a.nodes).decode(),a.digest])==["ready"]
            class Port:
                def action(self,cut):
                    tag,val=request(["select",cut]);assert tag=="accepted",val
                    return val
                def cross(self,cut,result):
                    assert request(["observe",cut,result])==["accepted",None]
            try:yield Port()
            finally:
                worker.stdin.close()
                assert worker.wait(timeout=5)==0

def warehouse():
    import route
    import reuse_old_byte as x
    import consume_warehouse as wh
    import consume_installed as prepared
    f=x.support(("pending","settled"))
    with patch.object(route,"readout",x.forecast):
        k,_=route.bind(5,False)
        root=frozenset(route.State(1,w) for w in f)
        a=compile_check(k,root,3,"warehouse:own-pose+qualified-return-source")
        # Transport callbacks and physical actions still come from the
        # native fixture; both software-commit histories are run unchanged.
        def execute(*args):
            prepared.readout=wh.readout
            with dispatch(a) as c,patch.object(prepared,"installed",lambda:c,create=True):
                return prepared.operate(*args)
        with patch.object(wh,"operate",execute),patch.object(route,"bind",side_effect=AssertionError("online model read")):
            with TemporaryDirectory() as d:
                for j,(when,w) in enumerate(product(("before","after"),("left","right"))):
                    r=Path(d)/str(j);r.mkdir()
                    x.test(r,when,f,w)
    print("Warehouse: observation-only installed image retains the exact old result, new inspection and diagnostic through four native cases.")

def brake():
    import verify_cut as vc
    import shape_bind as s
    import edge_installed as prepared
    f=s.family()+s.family(force=True)+s.family(capture=False)
    k=s.bind(True)
    root=frozenset(s.Node(w) for w in f)
    a=compile_check(k,root,3,"brake:live-grant+exact-occurrence-by-deadline")
    old=k.view
    with patch.object(k,"view",lambda n,m:None if n.phase==3 else old(n,m)):
        assert not k.direct(root,"qualified","local")
        refused(lambda:split(k,root,3,P.mint),"unserved prefix")
    # The two grant branches enter different suffixes of the same installed
    # image. verify_cut checks independent physical stop, occurrence,
    # application clock, restart before/after and current write permission.
    def bridge(root,unused,w,settle):
        with dispatch(a) as c,patch.object(prepared,"installed",lambda:c,create=True):
            return prepared.trial(root,(),w,settle)
    with patch.object(vc,"trial",bridge),patch.object(prepared,"bind",side_effect=AssertionError("online model read")):
        vc.main()
    print("Brake: same exported dispatcher uses a current grant and source-local observation across two separately certified suffixes.")
    print("Without a qualified observation only refusal is certified; independently feasible suffixes cannot be used on the wrong continuation cell.")

{"warehouse":warehouse,"brake":brake}[sys.argv[1]]()
