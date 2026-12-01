"""Load verified phases with one join point, without replacing the role policies."""
from pathlib import Path
s=Path('held/recheck.py').read_text()
old='def trial(root,prior,right_prior,mode,cross,kind):'
assert s.count(old)==1
s=s.replace(old,'def trial(root,prior,right_prior,mode,cross,kind,continue_route):')
old="            return complete,done,left.audit(),right.audit(),route('read'),tuple(r.tape)"
assert s.count(old)==1
s=s.replace(old,'''            tail=continue_route(r,route,done,kind)
            return complete,done,left.audit(),right.audit(),route('read'),tuple(r.tape),tail''')
Path('held/_recheck_join.py').write_text(s)
