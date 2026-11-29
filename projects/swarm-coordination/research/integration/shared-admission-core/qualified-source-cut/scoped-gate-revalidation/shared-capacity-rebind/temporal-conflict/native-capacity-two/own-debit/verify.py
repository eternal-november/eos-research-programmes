from pathlib import Path
from subprocess import check_output
from itertools import product

MODES = (
    "blind", "oracle", "mark-fit", "mark-tight", "unpriced", "other",
    "cue-separated", "cue-rebound", "cue-unchecked",
)

def reference(k, mode):
    r = "Base"
    m = False
    if mode == "mark-fit":
        m = (k == 1)
    if mode in {"mark-tight", "unpriced"}:
        m = (k == 2)
    if mode in {"other", "cue-separated", "cue-rebound", "cue-unchecked"}:
        m = (k <= 2)
    if mode in {"other", "cue-separated"}:
        r = "Other"
    main = {
        "blind":False, "oracle":k<=2, "mark-fit":m, "mark-tight":False,
        "unpriced":m, "other":m, "cue-separated":m, "cue-rebound":False,
        "cue-unchecked":m,
    }[mode]
    fits=(not main) or (k + int(m and r=="Base") + 1<=3)
    return f"{k} {mode} {int(m)} {'Base' if main else 'Spill'} {int(fits)}"

p = Path(__file__).with_name("observe")
n = 0
errs = []
for k,mode in product(range(1,4), MODES):
    got = check_output([p,str(k),mode],text=True).strip()
    assert got == reference(k,mode), (k,mode,got,reference(k,mode))
    if got.endswith(" 0"): errs.append((k,mode))
    n+=1
assert errs == [(2,"unpriced"),(2,"cue-unchecked")]
print(f"{n} native and direct traces; only two deliberately unpriced k=2 controls miss")
print("Cue@24 is identical across physical bindings, but consumes Base only after rebind")
