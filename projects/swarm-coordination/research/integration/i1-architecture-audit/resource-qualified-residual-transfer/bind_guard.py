"""Put the shared residual eligibility rule at the actual yard release site."""
from pathlib import Path
p=Path("exercise_detach.py")
s=p.read_text()
needle="    escrow=bool(detached and s and not applied and now+1<=min(w.due,expiry[signal]))"
assert s.count(needle)==1
s=s.replace("from pathlib import Path","from pathlib import Path\nfrom residual import Intake,disposition")
s=s.replace(needle,'''    remaining=frozenset(("local-writer","local-clock","durable-intake"))
        requirement=remaining  # validated from the same intake writer source
        i=Intake("new/work",s,expiry[signal],w.due,requirement,True) if s else None
        result=disposition(detached,"new/work",i,now,now+1,remaining,"new/work" if applied else None)
        escrow=result=="detached"''')
Path("guarded_yard.py").write_text(s)
