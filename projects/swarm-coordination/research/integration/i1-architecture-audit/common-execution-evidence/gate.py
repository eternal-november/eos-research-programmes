"""Finite evidence join: immutable complete traces, scoped claims, checked atoms."""
from csv import DictReader
from itertools import product
from pathlib import Path
import json
import sys
from capture import bind

SIDES=("north","south")
KINDS=("old","setup")
WORLDS=tuple(product(SIDES,KINDS))

def freeze(ob):
    raw,poses=ob
    return raw,tuple(map(tuple,poses))

def normalized_receipts(rs):
    assert len({r[0] for r in rs})==len(rs), "repeated keyed result"
    return {k:(t,tuple(json.loads(v))) for k,t,v in rs}

def read_case(lines,case,N):
    """Read effects from native replay, not final work mask or returned report."""
    # Preserve full external invocation sequence; it includes the real worker exit.
    assert [x[0] for x in lines]==["worker"]*6+["wire","worker","controller","worker"]
    prep,grant,crash,fault,t0,view,wire,retry,dispatch,t1=lines
    side,kind,arm=case.split("-")
    assert prep[1:]==[["init"],0,"ready"] and grant[1:]==[["first"],0,"applied"]
    assert crash[1:]==[["crash-entry",kind],82,None] and fault[1:]==[["fault",side],0,"applied"]
    assert t0[1:3]==t1[1:3]==[["truth"],0]
    assert dispatch[1:3]==[[arm,"current"],0]
    initial,suffix,after=(N.snap(N.plant.initial()),t0[3],t1[3])
    mid,prefix,owed_before=suffix
    last,rows,receipts=after
    assert rows[:len(prefix)]==prefix and len(prefix)==3
    assert json.loads(rows[-1][3])==last and json.loads(prefix[-1][3])==mid
    assert mid["phase"]==2 and mid["grant"]==2 and mid["blocked"]==side
    assert mid["owner"]==(N.W if side=="north" else N.E)
    assert (len(rows)==5 if kind=="old" else len(rows)==7)
    prev=initial
    actual={}
    side_actor=N.N if side=="north" else N.B
    active=N.W if side=="north" else N.E
    blocked=(2,1) if side=="north" else (2,3)
    safe=(2,3) if side=="north" else (2,1)
    ctrl_steps=[]
    latest=1;seen_grant=0
    for phase,tag,b,a in rows:
        before,after=map(json.loads,(b,a))
        x,y=freeze(before["image"]),freeze(after["image"])
        assert prev==x and before["grant"]==seen_grant and before["phase"]==phase
        if tag=="first:":
            assert phase==1 and seen_grant==0 and after["grant"]==1 and x==y
            seen_grant=1
        elif tag=="crash-entry:"+kind:
            assert phase==1 and seen_grant==1
            assert y==N.plant.pulse(x,[(N.S,N.A.FORWARD)])
            assert N.pos(x,N.S)!=N.GATE and N.pos(y,N.S)==N.GATE
            if kind=="old":actual["O"]=(1,(N.S,*N.GATE))
        elif tag=="fault:"+side:
            assert phase==2 and seen_grant==1 and after["grant"]==2
            assert y==N.plant.pulse(x,[(side_actor,N.A.FORWARD)])
            assert N.pos(x,side_actor)!=blocked and N.pos(y,side_actor)==blocked
            seen_grant=2
        elif tag.startswith("issue:"):
            when,kind_of_action,g=tag[6:].split(",")
            assert phase==int(when)==latest+1 and int(g)==seen_grant==after["grant"]==2
            latest=phase
            ctrl_steps.append(kind_of_action)
            if phase==2:
                assert kind_of_action==("right" if side=="north" else "left")
                turn=N.A.RIGHT if side=="north" else N.A.LEFT
                changes=[(N.S,turn),(N.D,N.A.FORWARD)]
            elif phase==3:
                assert kind_of_action=="exit"
                changes=[(N.S,N.A.FORWARD)]
            elif phase in (4,5) and kind=="setup":
                assert kind_of_action==("west" if side=="north" else "east") and "S" in actual
                changes=[(active,N.A.FORWARD)]
            else: raise AssertionError("command outside verified action oracle")
            assert y==N.plant.pulse(x,changes)
            if phase==2:
                assert N.pos(x,N.D)!=(4,4) and N.pos(y,N.D)==(4,4)
                actual["D"]=(2,(N.D,4,4))
            if phase==3:
                assert N.pos(x,N.S)==N.GATE and N.pos(y,N.S)==safe
                actual["S"]=(3,(N.S,*safe))
            if phase in (4,5) and N.pos(y,active)==N.GATE:
                assert N.pos(x,active)!=N.GATE and "O" not in actual and phase==5
                actual["O"]=(5,(active,*N.GATE))
        else:raise AssertionError("unknown recorded effect")
        assert len({p[:2] for p in y[1]})==len(y[1]),"duplicate occupied cell"
        prev=y
    assert set(actual)=={"O","D","S"} and actual==normalized_receipts(receipts)
    assert ctrl_steps==dispatch[3][0] and normalized_receipts(dispatch[3][1])==actual
    assert normalized_receipts(owed_before)==({"O":actual["O"]} if kind=="old" else {})
    expected_retry=["historical",1,[0,2,2]] if kind=="old" else ["stale",None]
    assert retry[1:]==[["retry","1","west"],0,expected_retry]
    # This observer view is not the closure policy's full internal transcript.
    assert view[1]==["view","timely"] and view[3][3]==side
    assert view[3][5]==(2 if kind=="old" else 0)
    cue="2"+side[0].upper()
    assert wire[1]==f"1 0 0 P Base {cue}\n2 1 0 P Q {cue}\n3 0 0 Q Base {cue}\n"
    assert wire[2].splitlines()==["-",f"P:Q:{cue}","-"]
    coarse=(side,bind([mid["phase"],mid["grant"],mid["image"]]))
    atoms=frozenset(("native-continuity","remote-cue-lost","side-duty","own-escape",
                     "exact-O","restart-retry","historical-O" if kind=="old" else "new-O"))
    return (side,kind),coarse,atoms,actual

def audit(envelope,atoms,offers,match,store_records):
    """Offer sets are independently established references. Match at full identity."""
    answer={}
    for w in envelope:
        choices=[]
        for a in atoms:
            choices.append({d for d in offers.get((w,a),()) if a in store_records[d][2]})
        if any(not c for c in choices):answer[w]="missing-evidence"
        elif not (set.intersection(*choices) & match[w]):answer[w]="no-common-run"
        else:answer[w]="witnessed"
    return answer

def main(root,source):
    sys.path.insert(0,str(root))
    import native
    # Scope metadata cannot assert an inventory promotion. Verify the exact
    # pinned census marks every linked row still open.
    with (root/"census954.tsv").open() as f:
        census={v["id"]:v for v in DictReader(f,delimiter="\t")}
    with Path(__file__).with_name("CLAIMS.tsv").open() as f:
        ids_read=[v["entry"] for v in DictReader(f,delimiter="\t")]
    assert ids_read==["F21","F22","A01","A02","A05"]
    assert all(census[k]["architecture_status"]=="open" for k in ids_read)
    data=json.loads(source.read_text())
    assert set(data)=={f"{s}-{k}-{arm}" for s,k,arm in product(SIDES,KINDS,("frozen","direct"))}
    records={}
    ids={}
    for key,events in data.items():
        rec=read_case(events,key,native)
        # Digest binds raw transcript and immutable declared case; compare full bytes
        # if a digest repeats. It is not authentication or a replacement for replay.
        d=bind([key,events])
        assert d not in records
        ids[key]=d;records[d]=rec
    match={w:{ids["-".join((*w,"frozen"))]} for w in WORLDS}
    offers={}
    for s,k in WORLDS:
        f=records[ids[f"{s}-{k}-frozen"]]
        o=records[ids[f"{s}-{k}-direct"]]
        assert f==o
        for a in f[2]:offers[((s,k),a)]=match[(s,k)]
    wanted=("native-continuity","remote-cue-lost","side-duty","own-escape","exact-O","restart-retry")
    assert set(audit(WORLDS,wanted,offers,match,records).values())=={"witnessed"}
    spliced=mutated=0
    for side in SIDES:
        exact=match[(side,"old")] | match[(side,"setup")]
        for k,other in (("old","setup"),("setup","old")):
            w=(side,k)
            assert records[next(iter(match[w]))][1]==records[next(iter(match[(side,other)]))][1]
            for atom in wanted:
                patch={**offers,(w,atom):match[(side,other)]}
                verdict=audit(WORLDS,wanted,patch,match,records)
                assert verdict[w]=="no-common-run"
                assert all(x=="witnessed" for z,x in verdict.items() if z!=w)
                # The usual independent existence test still passes.
                assert all(any(a in records[d][2] for d in patch[z,a]) for z,a in product(WORLDS,wanted))
                spliced+=1
        # Stronger contradiction: even allowing either run at the shared
        # visible cut, the old receipt and the new settling effect cannot coexist.
        coarse=(side,"coarse")
        o={(coarse,"historical-O"):match[(side,"old")],(coarse,"new-O"):match[(side,"setup")]}
        assert audit([coarse],("historical-O","new-O"),o,{coarse:exact},records)[coarse]=="no-common-run"
    for w,atom in product(WORLDS,wanted):
        patch={k:x for k,x in offers.items() if k!=(w,atom)}
        assert audit(WORLDS,wanted,patch,match,records)[w]=="missing-evidence"
        mutated+=1
    print("4 complete held-in source histories; 4 equally informed direct histories agree")
    print(f"{spliced} individually valid cross-branch substitutions and 2 mixed-settlement claims rejected")
    print(f"{mutated} absent observations remain missing-evidence, not violated claims")
    print("open: remote exact result return, external actuation atomicity, new case selection, full envelope")

if __name__=="__main__":main(*(Path(s).resolve() for s in sys.argv[1:]))
