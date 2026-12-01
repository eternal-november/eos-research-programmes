"""Deliver one live continuity-dependent result after a sampled formation cut."""
from collections import deque
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import json, sqlite3, sys
from crash_adapter import setup,opportunity,run,is_connected

sys.path.insert(0,str(Path(__file__).resolve().parent/'transport'))
from radio_io import Radio

NODES=('J','A','B','C','Surface2','Private','Far')
MANAGER='P'
USE=F(5,8)
CUT=F(1,8)
EXPIRIES={0:USE,1:F(1)}
MODES=('current','short','lost','stale','late','never-installed')

def shortest(verts,edges,src,dst):
    q=deque([(src,)])
    seen={src}
    while q:
        p=q.popleft()
        if p[-1]==dst:return p
        for v in sorted(verts-seen):
            if tuple(sorted((p[-1],v))) in edges:
                q.append((*p,v))
                seen.add(v)
    return None

def exhaustive(verts,edges,src,dst):
    rest=verts-{src,dst}
    for n in range(len(rest)+1):
        for p in permutations(sorted(rest),n):
            path=(src,*p,dst)
            if all(tuple(sorted(e)) in edges for e in zip(path,path[1:])):
                return path
    return None

def do(dim,epoch,added,verts,edges,mode,choose):
    a,z=added
    radio=Radio(6)
    with TemporaryDirectory() as w, sqlite3.connect(Path(w)/'effects.sqlite') as c:
        c.execute('create table effects (job text primary key, body blob not null)')
        def transmit(t,src,dst,data,off=False):
            return radio.send(str(float(t)),src,dst,data,off)[2]
        try:
            # The independent scheduled result uses neither the bridge nor
            # the report worker. It really reaches its own recipient.
            side=transmit(F(1,32),'Side','P',b'Q')
            assert side == b'Q'
            c.execute('insert into effects values (?,?)',('old-diagnostic',side))
            # A release is a separate administrative offer, not inferred
            # from geometric distance or from a planned removal. An actual
            # installed bridge sponsors it. This time-bounded permit is
            # authored for the experiment; not an upstream OMRS guarantee.
            emitted=mode!='never-installed'
            received=None
            if emitted and mode!='late':
                received=transmit(F(1,16),MANAGER,NODES[a],
                    bytes((epoch-int(mode=='stale'), int(mode!='short'))),mode=='lost')
            live=(received is not None and len(received)==2 and received[0]==epoch
                  and received[1] in EXPIRIES and EXPIRIES[received[1]]>USE)
            p=choose(verts,edges,a,z) if live else None
            if p:
                assert p[0]==a and p[-1]==z
                data=b'44'
                # Receiver commits only after last actual hop.
                for q,(u,v) in enumerate(zip(p,p[1:])):
                    t=USE
                    assert q==0 and CUT<=t and tuple(sorted((u,v))) in edges
                    data=transmit(t,NODES[u],NODES[v],data)
                    if not data:break
                if data:
                    assert data==b'44'
                    c.execute('insert into effects values (?,?)',('dependent-report',data))
            if mode=='late':
                assert transmit(F(3,4),MANAGER,NODES[a],bytes((epoch,1)))==bytes((epoch,1))
            return p,c.execute('select job,hex(body) from effects order by job').fetchall(),radio.tape
        finally:radio.close()

def main():
    count=good=0
    for dim in (2,3):
        s,c,r=setup(dim)
        for epoch,item in enumerate(s.leave_requests,1):
            bridge,=(e for e in r.switch_events if e.kind=='bridge_activation' and e.robot==item.robot)
            edge,=bridge.edges_added
            k=round(bridge.time/s.dt)
            verts,_,edges=opportunity(s,r,k,item.robot)
            assert run(s,c,r,k,item.robot,edges)
            p,possible,before=opportunity(s,r,k-1,item.robot)
            assert not is_connected(p,before) and is_connected(p,possible)
            assert edge in edges and edge not in before
            for m in MODES:
                use=(p,before) if m=='never-installed' else (verts,edges)
                a=do(dim,epoch,edge,*use,m,shortest)
                b=do(dim,epoch,edge,*use,m,exhaustive)
                assert a==b and bool(a[0])==(m=='current')
                assert a[1][-1]==('old-diagnostic','51') and len(a[1])==1+(m=='current')
                count+=1;good+=bool(a[0])
            print(dim,item.robot,round(bridge.time,2),edge,'one current receipt; five scoped refusals',flush=True)
    assert (count,good)==(24,4)
    print('24 matched native-report pairs, four complete; all independent results received')
if __name__=='__main__':main()
