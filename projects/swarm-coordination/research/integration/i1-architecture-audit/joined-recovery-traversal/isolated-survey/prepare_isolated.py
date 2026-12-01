from pathlib import Path
import sys
root=Path(sys.argv[1])
p=root/'held/_recheck_join.py'
text=p.read_text()
def use(a,b):
    global text
    assert text.count(a)==1,a
    text=text.replace(a,b)
use('def trial(root,prior,right_prior,mode,cross,kind,continue_route):',
    'def trial(root,prior,right_prior,mode,cross,kind,continue_route,while_partitioned,spent_before_rejoin=False):')
use("            assert route('overlap')==(0,3)\n            assert not gate",
    "            assert route('overlap')==(0,3)\n            in_gap=while_partitioned(r,route)\n            assert route('overlap')==(0,3)\n            assert not gate")
use("assert done==(expected and cross!='tight')",
    "assert done==(expected and cross!='tight' and not spent_before_rejoin)")
use('tuple(r.tape),tail','tuple(r.tape),tail,in_gap')
(root/'held/_while_partitioned.py').write_text(text)
