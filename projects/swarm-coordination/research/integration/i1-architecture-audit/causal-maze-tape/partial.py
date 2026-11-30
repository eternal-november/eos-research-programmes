"""Check what a split observer log actually forces, not one favorable merge."""
from audit import capture,scored,expected,row,F
from itertools import permutations,product
from collections import defaultdict

def order(nodes,arcs):
    before={v:set() for v in nodes}
    for x,y in arcs:before[y].add(x)
    seen=set();trace=[]
    while len(seen)<len(nodes):
        live=[n for n,s in before.items() if n not in seen and s<=seen]
        if not live:return None
        head=min(live);seen.add(head);trace.append(head)
    return tuple(trace)

def reaches(arcs,a,b):
    if a==b:return True
    seen={a}; todo=[a];dst=defaultdict(set)
    for x,y in arcs:dst[x].add(y)
    for s in todo:
        for t in dst[s]-seen:
            if t==b:return True
            seen.add(t);todo.append(t)
    return False

def before_some(nodes,arcs,receipts,decision):
    assert receipts and decision not in receipts
    forced=[s for s in receipts if reaches(arcs,s,decision)]
    if forced:return forced[0],None
    witness=order(nodes,arcs|{(decision,s) for s in receipts})
    assert witness is not None
    return None,witness

def ground(t):
    # Source projection; do not infer a cross-edge from equal clock text.
    ns=set(t['time'])
    groups={
      'broker':[z for z in t['time'] if z[0]=='wire'],
      'observer':[z for z in t['time'] if z[0] in ('proposal','qual','paths')],
      'source':[z for z in t['time'] if z[0]=='act'],
    }
    es={(u,v) for items in groups.values() for u,v in zip(items,items[1:])}
    at={v:i for i,v in enumerate(t['time'])}
    acks=[('wire',j) for j,(r,out) in enumerate(t['wire']) if row(r)[3]==out[2]==b'K']
    assert len(acks)==1
    ap=[('act',j) for j,(kind,_) in enumerate(t['act']) if kind=='panel']
    assert len(ap)==1
    ack,commit=acks[0],ap[0]
    close=('paths',1)
    requests=[('wire',j) for j,(r,out) in enumerate(t['wire']) if row(r)[1:4]==('J','B',b'Q') and out[2]==b'Q']
    assert len(requests)==1
    qs=('paths',0),requests[0]
    crossing=[qs,(ack,commit),(commit,close)]
    # The actual panel driver consumes that accepted custody prerequisite;
    # the geometry scorer consumes its returned installed mode on the tail.
    # Do not add side-diagnostic order as a prerequisite.
    signal=None
    if t['qual'] and t['qual'][0] is not None:
        if t['kind']=='flag':
            signal=(('act',0),('qual',0))
        else:
            h=[('wire',j) for j,(r,out) in enumerate(t['wire'])
               if row(r)[0]==F(7,2) and row(r)[1]=='C' and out[2] in (b'0',b'1')]
            assert len(h)==1
            signal=(h[0],('qual',0))
        crossing.append(signal)
    for x,y in crossing:assert at[x]<at[y]
    return ns,es,set(crossing),ack,commit,close,signal

def main():
    n=0
    for u in product(range(2),('raised','ground','off'),range(2)):
        t=capture('flag',u)
        if expected(t)[0]:
            s=scored(t,u);assert s==expected(t)
            check(t);n+=1
    for u in product(range(2),(33,35),('valid','late','stale','lost'),range(2),range(2)):
        t=capture('bound',u)
        if expected(t)[0]:
            s=scored(t,u);assert s==expected(t)
            check(t);n+=1
    lattice=0
    # Independent brute check of the disjunctive-before test for all
    # forward edge subsets of a five-node topological order and scopes.
    points=tuple(range(5));keys=list((a,b) for a in points for b in points if a<b)
    for mask in range(1<<len(keys)):
        edges={y for j,y in enumerate(keys) if mask&(1<<j)}
        extensions=[p for p in permutations(points) if all(p.index(a)<p.index(b) for a,b in edges)]
        for D in points:
            remaining=[s for s in points if s!=D]
            for rs in range(1,1<<len(remaining)):
                receipts={s for j,s in enumerate(remaining) if rs&(1<<j)}
                bit=all(any(p.index(s)<p.index(D) for s in receipts) for p in extensions)
                assert bool(before_some(points,edges,receipts,D)[0] is not None)==bit
                lattice+=1
    print(n,'successful native tapes retain a sparse causal cross-observer audit')
    print(lattice,'exact alternative-order obligations match exhaustive topological enumeration')
    print('missing custody-before-panel bridge admits an opposite order; independent report ordering need not be reconstructed')

def check(t):
    ns,base,bridges,ack,commit,close,signal=ground(t)
    es=base|bridges
    assert order(ns,es) is not None and reaches(es,ack,commit) and reaches(es,commit,close)
    a,alt=before_some(ns,es-{(ack,commit)},{ack},commit)
    assert a is None and alt.index(commit)<alt.index(ack)
    if signal is not None:
        producer,_=signal;dec=('proposal',0)
        assert reaches(es,producer,dec)
        a,alt=before_some(ns,es-{signal},{producer},dec)
        assert a is None and alt.index(dec)<alt.index(producer)
    independent=next(('wire',j) for j,(r,_) in enumerate(t['wire']) if row(r)[3]==b'G')
    assert not (reaches(es,independent,close) or reaches(es,close,independent))
    variant=order(ns,es|{(independent,close)})
    assert variant.index(independent)<variant.index(close)

if __name__=='__main__':main()
