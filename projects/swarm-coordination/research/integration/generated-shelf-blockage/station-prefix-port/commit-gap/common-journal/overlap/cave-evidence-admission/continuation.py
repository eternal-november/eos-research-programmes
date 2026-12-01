"""Same action-conditioned observation rule as the closed support check (#1428).
An old source may complete autonomously. Only the retired branch needs
courier action, and the courier cannot synthesize a retirement proof.
"""
from collections import defaultdict
from itertools import product

CASES=('landed','absent')
CMDS=('hold','retry')

def observation(place,actual,used,size):
    # All counted prior bytes and the optional frame are still charged
    # at the pinned one-byte terminal proof cut.
    return None if place=='J' and used+size+1>6 else actual

def permissible(act,actual,seen):
    # Retry is writable only following a terminal non-effect at this epoch.
    return (act=='hold' and actual=='landed' or
            act=='retry' and actual=='absent' and seen=='absent')

def policy(place,method,used,size):
    obs=tuple(dict.fromkeys(observation(place,actual,used,size) for actual in CASES))
    if method=='literal':
        for word in product(CMDS,repeat=len(obs)):
            out=dict(zip(obs,word))
            if all(permissible(out[observation(place,a,used,size)],a,observation(place,a,used,size)) for a in CASES):
                return out
        return None
    cells=defaultdict(list)
    for a in CASES:
        cells[observation(place,a,used,size)].append(a)
    out={}
    for x,cell in cells.items():
        common=[m for m in CMDS if all(permissible(m,a,x) for a in cell)]
        if not common:return None
        out[x]=common[0]
    return out

def select(options,method,used,size):
    for place in (*options,None):
        p=policy(place,method,used,size)
        if p is not None:return place,p
    raise AssertionError('underlying amendment has no protected policy')
