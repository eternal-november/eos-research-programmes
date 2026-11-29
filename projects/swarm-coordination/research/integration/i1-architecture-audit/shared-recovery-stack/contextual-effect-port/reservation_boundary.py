"""Source-reading probe for the actual admitted assembly hypothesis."""
from reservation_source import abstract,explore
from joint_source import Block,verify,JointFailure

def materials(s):
    a=abstract(s)
    logical=(a.capacity,a.resource,a.up,a.free,a.reservations,a.queue,
             a.applied,a.receipts,a.cost)
    owned=tuple((client,gen,acks) for client,gen,acks in zip(s.clients,s.generation,s.acks))
    physical=(s.capacity,s.resource,s.up,s.free,s.reservations,s.queue,
              s.applied,s.receipts,s.cost)
    return (physical,*owned),(logical,*owned)

def graph(states):
    pairs=dict(materials(s) for s in states)
    arity=len(next(iter(pairs)))
    domains=[{} for _ in range(arity)]
    for raw,profiles in pairs.items():
        for i,(w,p) in enumerate(zip(raw,profiles)):
            assert domains[i].get(w,p)==p
            domains[i][w]=p
    return tuple(tuple(Block(w,p) for w,p in d.items()) for d in domains),set(pairs),set(pairs.values())

for k in (1,2):
    src,_=explore(k,True)
    dst,_=explore(k,False)
    before,old,D=graph(src)
    after,new,E=graph(dst)
    assert D==E
    rs=tuple({b.raw:b.profile for b in xs} for xs in before)
    try: q=verify(before,after,old,new,rs,D)
    except JointFailure as e: print(k,e.args[0][:3])
    else:print(k,len(q.boundaries),len(old),len(new))
