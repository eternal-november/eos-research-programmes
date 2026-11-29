"""Rerun the selected #1086 policy in #956's casewise raw-outcome harness."""
import concurrent.futures as futures
from itertools import product
import runpy
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
import json

def scope():
    return list(product((-1,0,1),("fresh","lost","retired","transported"),
                        range(4),(False,True),(False,True)))

def paired(inputs):
    root,args=inputs
    # Explicit source import paths; neither candidate gets referee state.
    sys.path.insert(0,str(root/"original"))
    old=sys.argv[:]
    sys.argv=[str(root/"result/assembly.py"),str(root)]
    new=runpy.run_path(sys.argv[0])["candidate"]
    sys.argv=old
    import replay as source
    original=source.checked
    with TemporaryDirectory() as tmp:
        root=Path(tmp)
        baseline=root/"ordinary";contextual=root/"contextual"
        baseline.mkdir();contextual.mkdir()
        # Keep the native source, tool authority, observer, scenario and
        # bookkeeping fixed. Swap the contextual decision only.
        changed=original
        ordinary=lambda v,g: tuple(sorted(new(v,g)))
        source.checked=original
        left=source.test(contextual,*args[:-1],"core",args[-1])
        source.checked=ordinary
        try:
            right=source.test(baseline,*args[:-1],"core",args[-1])
        finally:
            source.checked=changed
    assert left==right,(args,left,right)
    # Preserve both exact semantic indices within the verified source family.
    a=left
    return str(args), {"stop":bool(a[4]),"side_stopped":a[5][:2]==[0,0],
                      "strict_boundary_refusal":a[3],
                      "current_action":a[4], "source_cut":int(a[1][3])}

if __name__=="__main__":
    path=Path(sys.argv[1]).resolve()
    with futures.ProcessPoolExecutor(max_workers=4) as pool:
        d=dict(pool.map(paired,((path,s) for s in scope())))
    assert len(d)==192 and all(o["side_stopped"] for o in d.values())
    assert sum(o["stop"] for o in d.values())==40
    print(json.dumps(d,sort_keys=True))
