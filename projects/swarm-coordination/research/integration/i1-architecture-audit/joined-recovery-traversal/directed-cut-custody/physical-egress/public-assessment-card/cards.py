"""Exposed development cards only; no independently selected cases."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).parent
variants=ROOT/'held/input/maze/variants'
CARDS={
 'kr':('F1_maze_s08_braid50_kr.sdf',((0,0),(1,0)),(((4,6),(5,6)),((6,6),(7,6)))),
 'rb':('F1_maze_s08_braid50_rb.sdf',((0,2),(0,3)),(((3,1),(4,1)),((3,6),(4,6)))),
 'tree':('F1_maze_s08_perfect_kr.sdf',((0,0),(0,1)),()),
 # This is a different explicitly supplied body of route obligations,
 # not a name change. The already exposed topological model is shared.
 'kr-west':('F1_maze_s08_braid50_kr.sdf',((0,0),(0,1)),(((6,6),(7,6)),((4,6),(5,6))))
}
def write(path,key):
    basename,short,panels=CARDS[key]
    sdf=variants/basename
    card={'layout':'assessor','map_sha256':hashlib.sha256(sdf.read_bytes()).hexdigest(),
          'short_edge':short,'possible_panels':panels}
    Path(path).write_text(json.dumps(card,sort_keys=True)+'\n')
    return sdf
