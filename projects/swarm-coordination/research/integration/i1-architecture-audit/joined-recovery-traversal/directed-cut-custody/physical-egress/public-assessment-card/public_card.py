"""Draft: validate a supplied civil mission card without receiving realized faults."""

def endpoint(x):
    if not isinstance(x,(list,tuple)) or len(x)!=2 or any(type(v) is not int or not 0<=v<8 for v in x):
        raise ValueError('unsupported integer grid endpoint')
    return tuple(x)

def named_edge(x,edge):
    if not isinstance(x,(list,tuple)) or len(x)!=2:raise ValueError('two endpoints required')
    a,b=map(endpoint,x)
    if sum(abs(i-j) for i,j in zip(a,b))!=1:
        raise ValueError('non-cardinal edge')
    return edge(a,b)

def validate(card,w):
    # Caller picks a public pinned map before running the evaluator;
    # the physical realization of either candidate panel is absent.
    if set(card)!= {'layout','short_edge','possible_panels'} or card['layout']!=w.NAME:
        raise ValueError('card fields or public layout mismatch')
    e=named_edge(card['short_edge'],w.edge)
    panel=tuple(named_edge(x,w.edge) for x in card['possible_panels'])
    if (e not in w.E or len(panel) not in (0,2) or len(set(panel))!=len(panel)
            or any(x not in w.E for x in panel)):
        raise ValueError('unsupported route or panel set')
    if any(e in w.mask(x) for x in panel):
        raise ValueError('a short permit does not certify physical clearance')
    return e,panel

def compile_card(card,w):
    e,params=validate(card,w)
    worlds=(None,)+params
    panels={h:({e}|w.mask(h) if h is not None else {e}) for h in worlds}
    common=set.union(*(set(x) for x in panels.values()))
    def sep(pos,m,h):
        a,b=map(w.xy,m)
        aim=tuple((x+y)/2 for x,y in zip(a,b))
        hit=w.ray(pos,aim,w.walls+((w.panel(h),) if h is not None else ()))[1]
        return hit==w.panel(m)[0]
    def cost(start,end):
        # All offsets derived on certified common edges. Each ray costs one.
        d0=w.distances(start,common)
        if end in d0:out=[d0[end]]
        else:out=[]
        for site in params:
            for pos in site:
                if pos not in d0:continue
                branch=[]
                for seen in (False,True):
                    support=[h for h in worlds if sep(pos,site,h)==seen]
                    if not support:continue
                    avoid=set.union(*(set(panels[h]) for h in support))
                    d=w.distances(end,avoid)
                    if pos not in d:break
                    branch.append(d[pos])
                else:out.append(d0[pos]+1+max(branch))
        return min(out,default=None)
    a,z=e
    return cost(a,z),cost(z,a)
