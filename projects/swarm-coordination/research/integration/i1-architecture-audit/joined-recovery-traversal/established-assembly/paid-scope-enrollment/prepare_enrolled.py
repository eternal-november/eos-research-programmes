"""Load verified phases with one join point, without replacing the role policies."""
from pathlib import Path
s=Path('held/recheck.py').read_text()
old='def trial(root,prior,right_prior,mode,cross,kind):'
assert s.count(old)==1
s=s.replace(old,'def trial(root,prior,right_prior,mode,cross,kind,continue_route,setup):')
old="            return complete,done,left.audit(),right.audit(),route('read'),tuple(r.tape)"
assert s.count(old)==1
s=s.replace(old,'''            tail=continue_route(r,route,done,kind)
            return complete,done,left.audit(),right.audit(),route('read'),tuple(r.tape),tail''')
a='            assert route(\'grant\')==(1,3,3)'
assert s.count(a)==1
s=s.replace(a,'            setup(r)\n'+a)
Path('held/_enrolled_recheck.py').write_text(s)
