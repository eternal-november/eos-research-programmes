"""Trusted source-local adapter for the first actuator occurrence only.
Database is one owner; there is no distributed transaction or real-device atomicity.
"""
import json

def dispatch(d,name,args,get,apply):
    claim,=args[:1]
    run,scope,slot,a,role=json.loads(claim)
    if slot!=0 or a!=1 or role!="old/first-pulse" or len(scope)!=64 or not run:
        raise ValueError("unqualified occurrence schema")
    if name=="arm":
        d.execute("begin immediate")
        if get(d)[3:5]!=(0,0):
            d.rollback();return "initial window closed"
        d.execute("update armed set live=0")
        d.execute("insert into armed values(?,1)",(claim,))
        d.commit();return "armed"
    if name=="evidence":
        row=d.execute("select answer from named where claim=?",(claim,)).fetchone()
        return json.loads(row[0]) if row else None
    erased=int(args[1])
    if name=="issue":
        d.execute("begin immediate")
        if d.execute("select live from armed where claim=?",(claim,)).fetchone()!=(1,):
            d.rollback();return ["unqualified issue"]
        return apply(d,0,0,1,erased,"direct",claim=claim,crash=args[2])
    if name!="resolve":raise ValueError(name)
    # Presence determines historical occurrence, not latest generation.
    # Fresh retry adjudication and its guarded physical transition share
    # this transaction. The actuator never reuses a spent slot.
    d.execute("begin immediate")
    row=d.execute("select answer from named where claim=?",(claim,)).fetchone()
    if row is not None:
        d.rollback()
        return ["read original",json.loads(row[0])]
    _,_,_,t,generation,permission=get(d)
    if t!=0:
        d.rollback();return ["no matching receipt"]
    if generation!=1 or not permission&2 or d.execute("select live from armed where claim=?",(claim,)).fetchone()!=(1,):
        d.rollback();return ["no live retry authority"]
    return ["fresh recovery",apply(d,0,generation,1,erased,"direct",claim=claim)]
