import json,sys
from pathlib import Path
rows=json.loads(Path(sys.argv[1]).read_text())
assert len(rows)==16
groups={}
for row in rows:
    side,init,stopped=row["history"]
    assert not stopped
    key=(side,init)
    variant=row["variant"]
    assert variant not in groups.setdefault(key,{})
    groups[key][variant]=row
assert len(groups)==4
for a in groups.values():
    both,one,late,zero=(a[x] for x in ("relay-and-revoke","relay-lost","revoke-at-commit","stay"))
    for r in a.values():
        assert r["motion_paid"] and r["side_paid"]
        assert r["diagnostic"]=="R:Base:d" and not r["primary_paid"]
        assert r["side_effect"]==zero["side_effect"] and r["outcome"]==zero["outcome"]
    assert zero["settled"] and not any(x["settled"] for x in (late,one,both))
    assert zero["remote_received"] and late["remote_received"]
    assert zero["callback"]==late["callback"]=="Q:Base:c"
    assert zero["attempted_key"]==late["attempted_key"]=="Q@2"
    assert late["active_key"]==both["active_key"]=="P@3"
    assert zero["active_key"]==one["active_key"]=="Q@2"
    assert all(x["receive_budget_at_close"]==64 for x in (zero,late))
    assert all(x["receive_budget_at_close"]==63 for x in (one,both))
    cut_fields=("remote_received","first","first_raw","report","callback",
                "settlement_attempt","attempted_key","settled","receive_budget_at_close")
    assert tuple(one[x] for x in cut_fields)==tuple(both[x] for x in cut_fields)
    assert not both["remote_received"] and not both["settlement_attempt"]
    assert both["callback"]=="-"
# Corroborate every positive or refused attempt at the authoritative
# write itself, rather than derive it from final aggregate status.
actual={}
for line in Path(sys.argv[2]).read_text().splitlines():
    e=json.loads(line)
    assert e["case"] not in actual
    actual[e["case"]]=e
assert len(actual)==24
for i,r in enumerate(rows):
    for arm in ("common","direct","established"):
        name=f"{i}-{arm}"
        if not r["settlement_attempt"]:
            assert name not in actual
            continue
        e=actual[name]
        assert e["body"]==e["after_body"]==e["reply_body"]==r["report"]
        assert e["before_scope"]==e["after_scope"]==[r["active_key"]]
        assert e["sent_peer"]==r["attempted_key"]=="Q@2"
        assert e["before"][1]==0 and e["after"][1]==int(r["settled"])
        assert e["accepted"]==r["settled"]
print("24 added actual writer transitions agree with the correct cut-local authority and immutable body.")
print("4 paired contextual families: late authority affects settlement after eligible receipt and is masked with relay loss. The later source grant still changes.")
print("16 held-in product histories / 48 executions. Actual independent motion and diagnostic survive all branches. Positive full service matches the ordinary and installed comparisons in 4 positive histories.")
