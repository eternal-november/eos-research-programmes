"""Earliest guaranteed finish, tie-broken by declared primitive order."""
from search import make
def selector(mode, grade, last_cut):
    planners=tuple(make(mode,grade,h) for h in range(1,last_cut+1))
    def decide(belief):
        if not belief:return None
        for plan in planners:
            actions=plan(belief)
            if actions:return actions[0]
        return None
    return decide
