"""Keep actual transmit/receive actors and physical sweeps from the prior replay."""
from pathlib import Path
p=Path('foot/maze/survey_world.py')
s=p.read_text()
a="assert NAME in choices\nSDF=Path(__file__).resolve().parents[2]/'held/input/maze/variants'/choices[NAME]"
b="""if NAME=='assessor':
    SDF=Path(environ['CIVIL_MODEL'])
else:
    assert NAME in choices
    SDF=Path(__file__).resolve().parents[2]/'held/input/maze/variants'/choices[NAME]"""
assert s.count(a)==1
p.write_text(s.replace(a,b))

p=Path('_contact_base.py')
s=p.read_text()
def one(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
one('from shape_policy import H,optic,removed,MAIN,A,Z','from typed_scope import H,optic,removed,MAIN,A,Z')
one("str(joined.ROOT/'detour_actor.py')","str(joined.ROOT/'typed_actor.py'),'out'")
one("            tag,url=json.loads(p.stdout.readline())\n            if tag=='scan-after-prefix':\n                cuts=traverse(url)+1\n                print(json.dumps(optic(h)),file=p.stdin,flush=True)",
"""            tag,url,*args=json.loads(p.stdout.readline())
            if tag=='inspect':
                cuts=traverse(url)+1
                pos=tuple(url[-1])
                site=tuple(map(tuple,args[0]))
                assert pos in site
                print(json.dumps(optic(pos,site,h)),file=p.stdin,flush=True)""")
p.write_text(s)

p=Path('run_contact.py')
s=p.read_text().replace('from shape_policy import NAME,durations','from typed_scope import NAME,durations')
p.write_text(s)
p=Path('run_egress.py')
s=p.read_text()
s=s.replace('from exit_plan import NAME,MAIN,A,Z,visible,select','from typed_scope import NAME,MAIN,A,Z,optic')
s=s.replace("str(ROOT/'exit_actor.py')","str(ROOT/'typed_actor.py'),'return'")
s=s.replace('ask(visible(place,site,return_panel))','ask(optic(place,site,return_panel))')
a='''        if return_panel is not None:
            # The very path just executed is no longer clear in the new
            # world. This assessor assertion is never available to the actor.
            assert any(block(u,v,bodies,RADIUS) for u,v in zip(outward_path,outward_path[1:]))'''
assert s.count(a)==1
s=s.replace(a,'''        stale=bool(return_panel is not None and any(
            block(u,v,bodies,RADIUS) for u,v in zip(outward_path,outward_path[1:])))''')
s=s.replace('return report,elapsed','return report,elapsed,stale')
s=s[:s.index('\ndef main():')]
Path('_typed_exit.py').write_text(s)
