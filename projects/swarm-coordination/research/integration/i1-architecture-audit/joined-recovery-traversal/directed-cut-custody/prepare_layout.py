"""Pin source importer, then parameterize only the documented planar family."""
from pathlib import Path
p=Path('foot/maze/world.py')
s=p.read_text()
def one(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
one('from pathlib import Path','from pathlib import Path\nfrom os import environ')
one('SDF=Path(__file__).with_name("F1_maze_s08_braid50_kr.sdf")','''# The map card is supplied to each local actor, not learned or leaked by a fault.
NAME=environ.get('CIVIL_LAYOUT','braid-kr')
choices={'braid-kr':'F1_maze_s08_braid50_kr.sdf',
         'braid-rb':'F1_maze_s08_braid50_rb.sdf',
         'tree':'F1_maze_s08_perfect_kr.sdf'}
assert NAME in choices
SDF=Path(__file__).resolve().parents[2]/'held/input/maze/variants'/choices[NAME]''')
one('==len(w.findall(".//collision"))==46','==len(w.findall(".//collision"))')
one('len({k for k,_ in b})==46','len({k for k,_ in b})==len(b)')
one('a,d,h=map(Q,shape.findtext("box/size").split())',
    'a,d,h=map(Q,shape.findtext("box/size").split())\n                assert min(a,d,h)>0')
p.with_name('survey_world.py').write_text(s)
