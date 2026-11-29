import copy
import json
from pathlib import Path
import sys

def verify(rows):
    indexed={}
    # Independent declared envelope, not inferred from passing trials.
    variants={"stay","move","relay-lost","move-empty","revoke-at-commit","early-stop"}
    observed=set()
    valid_expected=set()
    for side in ("north","south"):
        for kind in ("old","setup"):
            valid_expected |= {(side,kind,v) for v in variants if v!="early-stop" or kind=="setup"}
    positives=0
    for t in rows:
        side,kind,stopped=t["history"];variant=t["variant"]
        k=(side,kind,variant)
        assert k not in observed
        observed.add(k)
        assert stopped==(variant=="early-stop")
        given=[1 if side=="north" else 2,2,2]
        outcome=[1,[0,2,2]] if kind=="old" else (None if stopped else [5,given])
        assert t["outcome"]==outcome
        assert t["side_effect"]==(None if stopped else [5,[5,4,3]])
        assert t["diagnostic"]=="R:Base:d"
        assert t["primary_paid"]==(False if outcome else None)
        reached=outcome is not None and variant!="relay-lost"
        assert t["report"]==(outcome[1] if reached else None)
        assert t["first"]==(7 if reached else None)
        assert t["remote_received"]==reached
        if reached:
            body=outcome[1][0]
            assert t["first_raw"]=="P:Q:"+["o","w","e"][body]
        else:assert t["first_raw"]=="-"
        has_ack=reached and variant in {"stay","move","revoke-at-commit"}
        assert (t["callback"]!="-")==t["settlement_attempt"]==has_ack
        if has_ack:
            origin="P" if variant=="move" else "Q"
            stamp=origin+("@3" if origin=="P" else "@2")
            assert t["callback"]==origin+":Base:c"
            assert t["attempted_key"]==stamp
            assert t["active_key"]==("P@3" if variant=="revoke-at-commit" else stamp)
        expected=variant in {"stay","move"}
        assert t["settled"]==expected
        positives+=expected
    assert observed==valid_expected and len(rows)==22 and positives==8

def main():
    rows=json.loads(Path(sys.argv[1]).read_text());verify(rows)
    def wrong_old(r):r[0]["outcome"][1][0]=2
    def late(r):next(t for t in r if t["remote_received"])["first"]=9
    def disappear(r):r.pop()
    def false_credit(r):next(t for t in r if t["variant"]=="revoke-at-commit")["settled"]=True
    def nondurable(r):next(t for t in r if t["side_effect"])["side_effect"]=None
    for f in (wrong_old,late,disappear,false_credit,nondurable):
        alt=copy.deepcopy(rows);f(alt)
        try:verify(alt)
        except AssertionError:pass
        else:raise AssertionError("false ledger passed")
    print("Independent trace oracle checks exact payload, covered cases, side duty, and clock/epoch in 22 histories; five false ledgers rejected.")
if __name__=="__main__":main()
