"""Exact finite interval cover after a settled prefix, with existing retained loads."""
from functools import cache

def choose(classes, retained, available):
    # Each path edge is a batch whose predecessor is the immediately
    # preceding native station deposit. A loaded carrier may be used
    # for another edge only after its committed load has ordered delivery.
    @cache
    def paths(i,free,turn):
        if i==len(classes):return ()
        if i in retained:
            a,goods=retained[i]
            successor=paths(i+len(goods),free or (a,),turn)
            if successor is not None:return ((a,tuple(goods),True),)+successor
            return None
        if not free:return None
        following=min((j for j in retained if j>i),default=len(classes))
        choices=[]
        for end in range(i+1,min(i+3,following)+1):
            rest=paths(end,free,turn+1)
            if rest is not None:
                choices.append(((free[turn%len(free)],tuple(classes[i:end]),False),)+rest)
        if not choices:return None
        return min(choices,key=lambda path:(sum(not old for _,_,old in path),
                                            tuple(-len(goods) for _,goods,_ in path)))
    path=paths(0,tuple(available),0)
    return None if path is None else [(a,list(goods),keep) for a,goods,keep in path]
