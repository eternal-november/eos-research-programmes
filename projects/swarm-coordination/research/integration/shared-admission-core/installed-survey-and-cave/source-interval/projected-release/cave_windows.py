"""Use native sources and original four-arm motion/recovery; install the common port."""
from pathlib import Path
from contextlib import contextmanager
from fractions import Fraction as Q
import json,sys,os
from tempfile import TemporaryDirectory
from installation import installed,hashes
import cave_effect
HOME=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(HOME))
import evaluate_four as e
a=None
base_wire=None
record={}
all_claims=[]
clockout=[]
birth=None

def tap(r,t,src,dst,raw,*args,**kw):
    global birth
    body=base_wire(r,t,src,dst,raw,*args,**kw)
    if body is not None:
        at=str(Q(str(t)))
        record[(src,dst,body)]=at
        if src=='J' and dst=='Side' and body=='59':
            assert birth is not None
            with installed(birth/'verified-egress','cave','Side') as p:
                body=p('egress',src,dst,body,at)
                all_claims.append(['Side',p('audit')])
    return body

def from_tape(root):
    # All addresses here are the fixture's actual broker endpoints;
    # egress has its own local directory, not the terminal B ledger.
    return root.parent

@contextmanager
def shared(root,role):
    global birth
    birth=from_tape(root)
    mode='settlement' if role=='B' else 'custody'
    if mode=='custody':
        stamp=record.get(('P',role,'62'))
        if stamp is not None:
            with installed(root,'cave',role) as p:
                assert p('permit','P',role,'62',stamp)=='permit'
    # For a relay, restart the installed process after authorization,
    # before consuming custody. No extra permit is sent on the wire.
    with installed(root,'cave',role) as p:
        def accept(sender,body):
            if body is None:return None
            stamp=record.get((sender,role,body))
            assert stamp is not None
            return p(mode,sender,role,body,stamp)
        yield accept
        all_claims.append([role,p('audit')])

def run_profile(model,case,out):
    global a,base_wire
    import attribution as a
    base_wire=a.maps.wire
    e.public_preflight(e.vector(case)[1])
    a.maps.wire=tap
    a.relay.ledger=shared
    a.tail=cave_effect.factory(a,sys.argv[4])
    for arm in e.ARMS:
        all_claims.clear();record.clear()
        cave_effect.LOG.clear()
        result=e.run_arm(arm,e.vector(case))
        result['physical_scope']=list(cave_effect.LOG)
        assert len(cave_effect.LOG)==1
        result['common_claims']=list(all_claims)
        out.append(result)
def main():
    if len(sys.argv)!=5:raise ValueError('scenario')
    card,case=map(lambda x:e.read(HOME/x),sys.argv[2:4])
    assert type(card)is dict and card.keys()=={'map','relays'}
    out=[]
    with TemporaryDirectory() as d:
        for field,env in [('map','CIVIL_MAP_SUPPORT_CARD'),('relays','CIVIL_RELAY_CARD')]:
            f=Path(d)/(field+'.json');f.write_text(json.dumps(card[field],sort_keys=True))
            os.environ[env]=str(f)
        run_profile(card,case,out)
    print(json.dumps(dict(case=Path(sys.argv[3]).name,scope=sys.argv[4],installation=hashes(),arms=out),sort_keys=True))
if __name__=='__main__':main()
