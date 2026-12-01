"""Verify the model/observation boundary before running the native profiles."""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
from contextlib import contextmanager
import json,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from kernel import Alternative,compile_policy
from interfaces import RequestEvidence,HeldRoute
from profiles import commission,prepare,at_use

def compare(rows,actions):
    f=compile_policy(rows,actions)
    assert f==compile_policy(rows,actions,reference=True)
    return f

r=[Alternative('a',None,frozenset({'A'})),Alternative('b',None,frozenset({'B'}))]
assert compare(r,'AB') is None
assert compare([Alternative(x.label,x.label,x.lawful) for x in r],'AB')=={'a':'A','b':'B'}
for domain in ('cave','warehouse'):
    for profile,g in (('fixed','J'),('third','J'),('move',None),('split','Side')):
        m=commission(domain,profile)
        assert prepare(m)==prepare(m,reference=True)==g
    b=commission(domain,'move')
    m=b.mission
    source=RequestEvidence(m.required_kind,m.required_source,1,Q(2))
    other=RequestEvidence('commissioned-read' if domain=='cave' else 'terminal-absence',m.required_source,1,Q(2))
    exact=HeldRoute('P',1,'A',Q(3),Q(5))
    assert at_use(b,source,exact,Q(4),Q(5))=={'kind':'request','route':'A'}
    for p in (HeldRoute('P',1,'A',Q(3),Q('4.875')),HeldRoute('P',0,'A',Q(3),Q(5)),
              HeldRoute('U',1,'A',Q(3),Q(5)),HeldRoute('P',1,'A',Q('4.125'),Q(5)),None):
        assert at_use(b,source,p,Q(4),Q(5))['kind']=='hold'
    assert at_use(b,other,exact,Q(4),Q(5))['kind']=='hold'
    assert at_use(b,RequestEvidence(m.required_kind,m.required_source,0,Q(2)),exact,Q(4),Q(5))['kind']=='hold'

@contextmanager
def role(root,mission):
    with Popen([sys.executable,'-I','-B',str(ROOT/'dispatcher.py'),mission,'4','5'],cwd=root,
           stdin=PIPE,stdout=PIPE,text=True) as p:
        def run(*row):
            print(json.dumps(row),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        try:yield run
        finally:
            p.stdin.close()
            assert p.wait(timeout=5)==0
            p.stdout.close()

for mission in ('cave','warehouse'):
    with TemporaryDirectory() as root:
        with role(root,mission) as ctl:
            assert ctl('install','move','scoped')=={'kind':'installed','place':None}
            m=commission(mission,'move').mission
            r=dict(kind=m.required_kind,source=m.required_source,occurrence=1,delivered_at='3')
            bad=dict(source='P',occurrence=1,route='B',delivered_at='4',valid_through='9/2')
            assert ctl('record',dict(request=r,held=bad))=={'kind':'recorded'}
        with role(root,mission) as ctl:
            assert ctl('resolve')=={'kind':'hold','why':'no common lawful continuation'}
print('typed receipt kinds, wrong/late/expired proof and exact ambiguity: passed')
