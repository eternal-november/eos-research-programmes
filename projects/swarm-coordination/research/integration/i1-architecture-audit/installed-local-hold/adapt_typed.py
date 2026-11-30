"""Modify only the held-in adapter, not pinned sources or the checker."""
from pathlib import Path
from adapt_candidate import *
p=Path("yard/local_trial.py")
s=p.read_text()
pieces=[
('def trial(parent,w,bound,crash):','def trial(parent,w,bound,crash,policy,complete,control=False):'),
('        plan=2\n        assert bound==1','''        assert bound==1
        proposal=policy(seen,int(far),w.cap,w.due,bound)
        assert proposal=="propose-2"'''),
('        a2=act(a,path,"rebind",2);a3=act(a,path,"state",3)','''        a2=act(a,path,"rebind",2)
        # Independent current cut read at the source-side holder. The cut
        # cannot be copied from remembered quote content. Transfer to the
        # local dispatch port is a new trusted collocated adapter, separate
        # from the requester. The staged model serializes this with binding.
        with closing(sqlite3.connect(a.as_uri()+"?mode=ro",uri=True)) as src:
            route,epoch,upto,last=src.execute("select route,epoch,upto,last from facts").fetchone()
        assert (route,epoch,upto)==tuple(a2) and last==2
        # Independent ordinary guard with the same legal local access.
        # It uses remaining headroom rather than the installed proposal's
        # observed cue; its authority check is at this same source cut.
        if control:
            direct = (route,epoch)==("Far",1) and min(upto,w.due)-bound>=2 and w.cap-int(far)>=4
            plan=2 if direct else 0
        else:plan=2
        a3=act(a,path,"state",3)'''),
('        assert bool(ref)==(not expect)','        assert bool(ref)==(not expect and not control)'),
('    return paid,S,applied,I','    record=(bool(paid),S,applied,bool(I),spent)\n    complete(*record)\n    return record')]
for a,b in pieces:
    assert s.count(a)==1,a
    s=s.replace(a,b)
p.with_name("qualified_trial.py").write_text(s)
