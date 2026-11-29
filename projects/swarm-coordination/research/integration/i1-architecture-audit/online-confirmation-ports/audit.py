"""Independent effect-log verifier. No live controller imports it."""
import copy
import json
from pathlib import Path
import sys

def peer(g):
    return f"{g['name']}@{g['epoch']}"

def verify(rows):
    settled=rejected=0
    for r in rows:
        e=r["effect_port"]; sent=e["sent"]; scope=e["scope"]
        assert e["scope"]==r["issue"]
        eligible=(r["issue"]["qualified"] and r["issue"]["first"] is not None
                  and r["issue"]["first"]<=8 and r["issue"]["cut"]<=10)
        assert bool(sent)==eligible
        if sent:assert sent["origin"]==r["issue"]["authority"]
        else:assert e["raw"]=="-"
        received=bool(sent and e["raw"]==f"{sent['origin']['name']}:Base:{sent['token']}")
        proposed=received and sent["origin"]==e["current"]==scope["authority"] and sent["cut"]<=e["cut"]<=10
        assert r["attempted_db"]==proposed
        may_commit=proposed and r["commit_epoch"]==peer(sent["origin"])
        assert r["paid"]==bool(may_commit)
        settled+=r["paid"]
        rejected+=int(proposed and not r["paid"] and not r.get("release_check",False))
        assert r["diagnostic"]=="P:Base:d" and r["side_effect"]==[0,0,-1,2]
        assert r["receive_debit"]==63+int(received or r["optional_paid"])
    assert len(rows)==120 and settled==16 and rejected==6

def test(path):
    r=json.loads(Path(path).read_text())
    verify(r)
    def cut_claim(x):
        next(t for t in x if t["paid"])["issue"]["first"]=9
    def stale_claim(x):
        next(t for t in x if t["attempted_db"] and not t["paid"])["paid"]=True
    def earlier_wrong_epoch(x):
        next(t for t in x if t["paid"])["commit_epoch"]="Q@999"
    def side_drop(x):
        x[0]["side_effect"]=[]
    for mutate in (cut_claim,stale_claim,earlier_wrong_epoch,side_drop):
        repro=copy.deepcopy(r);mutate(repro)
        try:verify(repro)
        except AssertionError:pass
        else:raise AssertionError("accepted a falsified effect log")
    print("Independent verifier checks 120 real effect logs and rejects four falsified credit/authority/service histories.")
if __name__=="__main__":test(sys.argv[1])
