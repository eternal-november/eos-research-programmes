from pathlib import Path
from itertools import product
from subprocess import run
from tempfile import TemporaryDirectory
from dataclasses import replace
import json,sqlite3,sys
from collections import Counter
from radio_bind import Provider,Case,World,capture
from synth import State
from activation import init,op,SCOPE
from admission import request,QualifiedPrefix,installed_plan
R=Path(__file__).resolve().parent
ENVELOPES={
 'either':(World(False,True,True),World(True,False,False),World(True,True,True)),
 'late':(World(False,True,True),),
 'may all fail':(World(False,True,True),World(False,False,False),World(True,False,False)),
}
def cases(name):
    return tuple(Case(v,w) for v,w in product(range(3),ENVELOPES[name]))
def main():
    assert [capture(o) for o in range(3)]==[0,1,2]
    out=Counter()
    with TemporaryDirectory() as t:
        root=Path(t)
        i=0
        for typ,cap,early,world,wrong,crash in (
            (name,cap,early,w,wrong,crash) for name in ENVELOPES for
             cap,early,w,wrong,crash in product((4,5),('skip','reserve'),cases(name),(False,True),(False,True))):
            i+=1
            d=root/str(i); init(d,8)
            with sqlite3.connect(d) as sql:sql.execute('create table installs (scope text, epoch int, plan text)')
            provider=Provider(cap)
            phase=provider.advance(State(1,world,True),early,2)[0]
            prefix=QualifiedPrefix(SCOPE,2,7 if wrong else 8,early,phase.observed)
            job={'path':str(d),'type':typ,'cap':cap,'prefix':list(prefix.__dict__.values()),'die':crash}
            got=run([sys.executable,'-B',str(R/'admission_check.py'),json.dumps(job)],capture_output=True)
            eligible=(not wrong and (phase.observed!='-' or cap==5 and typ=='late'
                    or cap==5 and typ=='either' and early=='reserve'))
            assert got.returncode==(73 if eligible and crash else 0),got.stderr
            if got.returncode==0:
                status,plan=json.loads(got.stdout)
                assert status==('unqualified' if wrong else 'active' if eligible else 'unsupported')
            assert op(d,'read')[0]==('audit owed' if eligible else 'open')
            if eligible:
                act,=installed_plan(d)
                use=provider.advance(phase,act,2)[0]
                assert use.work==7
                # Revocation affects new activations, not the already
                # committed instance or the missing reply.
                assert op(d,'rotate',9)==('rotated',9)
                assert request(d,9,prefix,provider,(),0)==('inherited',8)
            else:
                assert installed_plan(d) is None
                # The already owed report still has its reserved capacity.
                assert provider.advance(replace(phase,query=False),'use-present',2)[0].work==7
            out['active' if eligible else 'not activated']+=1
        # An actual additional post-commit loss was outside the
        # admitted late-only family. Accounting still keeps the debt.
        d=root/'after-commit-loss'; init(d,8)
        with sqlite3.connect(d) as sql:sql.execute('create table installs (scope text, epoch int, plan text)')
        p=Provider(5)
        prefix=QualifiedPrefix(SCOPE,2,8,'skip','-')
        assert request(d,8,prefix,p,cases('late'),2)==('active','read-late')
        successor=p.advance(State(1,Case(1,World(False,False,False)),True),'skip',2)[0]
        assert p.advance(successor,'read-late',2)[0].work==0
        assert op(d,'read')==('audit owed',8)
        assert p.advance(replace(successor,query=False),'use-present',2)[0].work==7
    print(dict(sorted(out.items())))
    assert sum(out.values())==336

def worker(job):
    p=job['prefix'];p[0]=tuple(p[0])
    print(json.dumps(request(job['path'],8,QualifiedPrefix(*p),Provider(job['cap']),cases(job['type']),2,job['die'])))
if __name__=='__main__':
    if len(sys.argv)>1:worker(json.loads(sys.argv[1]))
    else:main()
