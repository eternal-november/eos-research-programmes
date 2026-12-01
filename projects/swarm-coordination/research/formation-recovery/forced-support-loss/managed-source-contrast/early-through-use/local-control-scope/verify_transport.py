"""Consume source-qualified exact endpoint results on the pinned charge simulator."""
from collections import Counter
from contextlib import closing
from pathlib import Path
import json,sys
STAGE=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(STAGE/'transport'))
from radio_io import Radio
N=('J','A','B','C','Surface2','Private','Far')
target=.035

def radio(edge,stats,mode):
    # All authorized endpoints can elect to report their OWN observed move.
    # The right does not grant access to the other endpoint's measurement.
    peers=tuple(N[i] for i in edge)
    world=stats['at_use']
    outcomes=[]
    with closing(Radio(6)) as r:
        s=r.send('0.03125','Side','P',b'Q')
        assert s[2]==b'Q'
        for n,(i,u,v) in enumerate(zip(edge,peers,reversed(peers))):
            old=r.send(('0.375','0.376')[n],u,v,b'4')
            assert old[2]==b'4'
        if mode=='older':
            for v,t,sender in zip(peers,('0.5','0.501'),('Side','P')):assert r.send(t,sender,v,b'OLD45')[2]==b'OLD45'
        for n,(i,u,v) in enumerate(zip(edge,peers,reversed(peers))):
            assert world is not None
            attained=world[str(i)]>=target
            got=r.send(('0.625','0.626')[n],u,v,bytes((0x4d,i)),mode=='loss')[2] if attained else None
            assert (got==bytes((0x4d,i)))==(attained and mode=='ok')
            outcomes.append(bool(got))
        return tuple(outcomes),len(r.tape)

def main():
    rows=list(map(json.loads,Path(sys.argv[2]).read_text().splitlines()))
    seen=set();counts=Counter();support=set();wins=[]
    for x in rows:
        id=(x['dimension'],x['failed'],x['start'],tuple(x['edge']))
        u=(id,x['actor'],x['drift'],x['signal'])
        assert u not in seen
        seen.add(u)
        support.add(id)
        s=x['scoped'];b=x['blanket'];raw=x['unbound']
        assert s['qualified'] and b['qualified']
        assert s['high']<(1.6 if id[0]==2 else 1.65)
        if x['signal']=='stale' and x['actor'] not in x['edge']:
            assert not s['holds'] and raw['difference']<1e-8
            counts['retained_rows']+=1
        if x['signal']=='stale' and x['actor'] in x['edge']:
            assert s['holds'] and ({k:v for k,v in s.items() if k!='values'}=={k:v for k,v in b.items() if k!='values'}) and raw['difference']>1e-3
            counts['wrong_fresh_scope']+=1
        if x['signal']=='missing':
            assert s['holds']
        for mode in ('ok','loss','older'):
            a,na=radio(x['edge'],s,mode); d,nd=radio(x['edge'],b,mode)
            counts['replays']+=2
            for i,good,coarse in zip(x['edge'],a,d):
                if good and not coarse:wins.append((*id[:3],x['actor'],x['drift'],i))
                if good!=coarse:assert mode=='ok' and x['signal']=='stale' and x['actor'] not in x['edge']
            counts['scoped_endpoint_reports']+=sum(a)
            counts['blanket_endpoint_reports']+=sum(d)
    for id in support:
        t=[v for v in seen if v[0]==id]
        actors={v[1] for v in t if v[1] is not None}
        assert len(t)==2+4*len(actors)
    assert len(support)==4 and len(seen)==len(rows)
    assert len(rows)==84
    assert counts['scoped_endpoint_reports']>counts['blanket_endpoint_reports']
    assert wins
    print(json.dumps(dict(families=len(support),trajectories=len(seen),wins=wins,counts=dict(counts)),sort_keys=True))
if __name__=='__main__':main()
