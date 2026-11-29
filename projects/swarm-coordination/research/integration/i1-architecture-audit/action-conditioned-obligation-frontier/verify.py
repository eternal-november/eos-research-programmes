from dataclasses import dataclass
from pathlib import Path
import sys,json
from itertools import product

@dataclass(frozen=True)
class Delta:
    remove:frozenset
    add:frozenset
    def act(self,owing):
        return (owing-self.remove)|self.add
    def then(self,n):
        return Delta(self.remove|n.remove,(self.add-n.remove)|n.add)

@dataclass(frozen=True)
class Row:
    cut:int
    phase:str
    paid:bool
    announced:bool
    camera:bool
    floor:bool
    scores:int
    notifications:int
    alternate_camera:bool
    alternate_arm:bool

def parse(line):
    _,branch,cut,phase,*xs=line.split()
    return int(branch), Row(int(cut),phase,*(bool(int(v)) if i not in {4,5} else int(v)
                                                           for i,v in enumerate(xs)))
OLD="trial.old#1"
NEW="trial.successor#1"
SIDE="retained.unrelated"  # symbolic sentinel; not scored as ARIAC work
TAGGED_NEW=(NEW,OLD)
A=frozenset()
F=frozenset({OLD,SIDE})

class Ledger:
    def __init__(self):
        self.owing=F
        self.archive=A
        self.sequence=Delta(A,A)
    def accept(self,paid,born):
        keys=frozenset(x[0] for x in born)
        assert all(trigger in self.archive|paid for _,trigger in born)
        assert keys.isdisjoint(self.archive|paid|self.owing)
        assert paid<=self.owing
        d=Delta(paid,keys)
        self.sequence=self.sequence.then(d)
        self.archive|=paid
        self.owing=d.act(self.owing)
        assert self.sequence.act(F)==self.owing
        assert self.owing.isdisjoint(self.archive)

def not_ruled_out_by_health(owed,live,available):
    # Restrict to ordinary candidate issuing roles; no alternative role
    # is granted physical or legal capability by this monitor.
    return frozenset(x for x,cap in live.items() if x in owed and available[cap])

def qualify(rows):
    n=Ledger()
    mut_flags=[]
    prev=None
    cached_plan_map={OLD:"floor",NEW:"camera"}
    for r in rows:
        assert r.scores==int(r.paid) and r.notifications==int(r.announced)
        assert r.announced<=r.paid
        if prev:
            assert prev.paid<=r.paid and prev.announced<=r.announced
            assert r.cut>=prev.cut
        else:
            assert not r.paid and not r.announced and r.camera and r.floor
        p=bool(r.paid and not (prev and prev.paid))
        a=bool(r.announced and not (prev and prev.announced))
        assert not p or r.phase=="after_submit"
        assert not a or r.phase=="after_update"
        n.accept(frozenset({OLD}) if p else A,frozenset({TAGGED_NEW}) if a else A)
        # Direct stock-state classification; neither a duty nor a resource
        # is inferred from the other. Reading flags is evaluator-only.
        ref=frozenset({SIDE}|(set() if r.paid else {OLD})|({NEW} if r.announced else set()))
        assert n.owing==ref
        b=not_ruled_out_by_health(n.owing,cached_plan_map,{"camera":r.camera,"floor":r.floor})
        direct=frozenset(v for v,t in ((OLD,not r.paid and r.floor),
                                       (NEW,r.announced and r.camera)) if t)
        assert b==direct
        mut_flags.append((n.owing,b))
        prev=r
    return mut_flags,n

def writer(rows):
    for r in rows:
        k=r["key"]
        older=frozenset({k}) if r["before"][1]==0 else A
        paid=frozenset({k}) if r["accepted"] else A
        assert paid<=older
        d=Delta(paid,A)
        after=d.act(older)
        assert after==older-paid
        assert (k in after) == (r["after"][1]==0)

by={0:[],1:[],2:[]}
for l in Path(sys.argv[1]).read_text().splitlines():
    if l.startswith("CUT "):
        b,r=parse(l)
        by[b].append(r)
assert list(map(len,by.values()))==[3,4,4]
quiet,quietL=qualify(by[0]); live,liveL=qualify(by[1])
unaffected,_=qualify(by[2])
assert by[0][0] == by[1][0]
assert by[1][:2] == by[2][:2]
assert live[1]==(frozenset({SIDE}),A)
assert live[2]==(frozenset({SIDE,NEW}),A)
assert live[3]==live[2]
assert unaffected[2]==(live[2][0],frozenset({NEW}))
assert quiet[-1]==(F,frozenset({OLD}))
assert all(r.alternate_camera and r.alternate_arm for r in by[1])
assert not by[1][2].camera and not by[1][2].floor
# Subtract-only understates the owed frontier, but cannot be used to
# infer a capacity gain. Work remains explicitly owing if unsupported.
assert F-liveL.archive == frozenset({SIDE})
assert liveL.owing-F == frozenset({NEW})

# Runtime check against a direct "last writer" map that uses event order.
keys=frozenset(range(3))
subsets=[frozenset(i for i,b in enumerate(t) if b) for t in product((0,1),repeat=3)]
count=0
for owed,kill1,add1,kill2,add2 in product(subsets,repeat=5):
    comb=Delta(kill1,add1).then(Delta(kill2,add2)).act(owed)
    direct=frozenset(k for k in keys if k in add2 or
                       k not in kill2 and (k in add1 or k not in kill1 and k in owed))
    assert comb==direct
    count+=1
print(f"{count} full finite three-name compositions agree with direct event-order check.")
print("Eleven pinned ARIAC causal cuts agree with the direct source projection. The same settled order has distinct camera residuals in the two qualified contexts. A subtractive ledger loses the successor in both.")
old=[json.loads(l) for l in Path(sys.argv[2]).read_text().splitlines()]
assert len(old)==102
writer(old)
print("102 earlier source-owned writer transitions reproduce the no-birth rule, including affected refusals.")
