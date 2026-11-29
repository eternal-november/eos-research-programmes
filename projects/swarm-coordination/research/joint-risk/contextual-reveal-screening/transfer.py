"""Exact re-expression of an existing fixed-clock source's risk test.

No new portal data, schedules, counterfactual candidate policies or source
worlds. Stale resampling is a negative control, not the inherited policy.
"""
from fractions import Fraction as Q
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json
import inherited as src

def budgets(worlds,old_flags,diagnostic,cells,options):
    # The selected policy is a table on the source's actual declared observation,
    # not an action vector chosen after the evaluator sees the sealed clock.
    results=[]
    for actions in product(options,repeat=len(cells)):
        emitted={}
        for i,cell in enumerate(cells):
            for t in cell:
                emitted[t]=(i,t in diagnostic,t in actions[i])
        old_hit={t for t in worlds if any(old_flags[t])}
        new_hit={t for t,y in emitted.items() if y[1] or y[2]}
        q_rows=[]
        n=len(worlds)
        for removed in worlds:
            source=worlds-{removed}
            # One fixed law at this extreme point, retained jointly throughout.
            past=Q(len(old_hit&source),n-1)
            got=Q(len(new_hit&source),n-1)
            actual=Q(len((old_hit|new_hit)&source),n-1)
            unqualified= past + (1-past)*got
            # Actual source conditional compared to the stale module with only
            # the original (here constant) prefix. It is exact iff all positive
            # old-vector fibres see equal distributions of emitted results.
            matches=Counter(emitted[t] for t in source)
            fibres={}
            for t in source:
                fibres.setdefault(old_flags[t],[]).append(t)
            screen=all(all(Q(sum(emitted[t]==y for t in block),len(block))==Q(k,n-1)
                           for y,k in matches.items()) for block in fibres.values())
            # A match of the entire law entails a match of the selected risk.
            if screen:assert actual==unqualified
            # More permissive replacement: it lawfully conditions on the
            # observed cell, but still joins independent residual draws
            # inside that cell instead of using the same source history.
            read_only=Q(0)
            fine=True
            for cell in cells:
                local=cell&source
                if not local:continue
                phase=Q(len(local),n-1)
                past_c=Q(len(old_hit&local),len(local))
                got_c=Q(len(new_hit&local),len(local))
                read_only+=phase*(past_c+(1-past_c)*got_c)
                seen=Counter(emitted[t] for t in local)
                for block in fibres.values():
                    part=[t for t in block if t in local]
                    if part and any(Q(sum(emitted[t]==y for t in part),len(part))!=Q(k,len(local))
                                    for y,k in seen.items()):
                        fine=False
            if fine:assert actual==read_only
            q_rows.append((removed,actual,unqualified,screen,read_only,fine))
        results.append((actions,tuple(q_rows)))
    return results

def check(portals):
    c=Counter()
    witnesses={}
    take=lambda key,information:witnesses.setdefault(key,information)
    for pi,p in enumerate(portals):
        for n in (4,6,8,10,12):
            worlds=set(range(n))
            k=n//2
            event=src.requests(p,n)
            for old in combinations(range(n),k):
                old_events=tuple(event(j,i) for i,j in enumerate(old))
                A=set.union(*old_events)
                old_flags={t:tuple(t in row for row in old_events) for t in worlds}
                x,y,*_=sorted(worlds-A)
                options=(event(x,n),event(y,n))
                good={x,*sorted(worlds-{x,y})[:k-1]}
                bad={x,y,*sorted(worlds-{x,y})[:k-2]}
                for name,first in (('good',good),('aliased',bad)):
                    cells=(first,worlds-first)
                    for d in (min(A),x):
                        D=event(d,n+1)
                        rows=budgets(worlds,old_flags,D,cells,options)
                        # Cross-check both selection and verification, not just
                        # a convenient favorable policy.
                        certified=min(max(v[1] for v in q) for _,q in rows)
                        assert certified==src.exact(n,A,D,cells,(options,options))
                        c['original comparisons']+=1
                        for picks,values in rows:
                            c['policies']+=1
                            label=(pi,n,list(old),name,d,[list(p) for p in picks])
                            cert=max(v[1] for v in values)
                            stale=max(v[2] for v in values)
                            if cert==Q(k,n-1) and stale>cert:
                                take('false_refusal',(*label,str(cert),str(stale)))
                            if stale<cert:take('optimistic',(*label,str(cert),str(stale)))
                            cue_only=max(v[4] for v in values)
                            if cue_only!=cert:
                                take('cue_alone_misses',(*label,str(cert),str(cue_only)))
                            for removed,true,wrong,screen,read_only,fine in values:
                                c['vertex tests']+=1
                                c['screen failed']+=not screen
                                c['inflated loss']+=true<wrong
                                c['understated loss']+=true>wrong
                                c['cell conditioning loss disagreement']+=true!=read_only
                                c['cell conditional screen failed']+=not fine
    assert c['original comparisons']==sum(src.total(p) for p in portals)
    assert {'false_refusal','optimistic','cue_alone_misses'}<=witnesses.keys()
    return {'counts':dict(c),'witnesses':witnesses,
            'source_scope':'model with one fixed stamped clock and the original authored diagnostic/readout, not a live or field REVEAL'}

if __name__=='__main__':
    p=[json.loads(line) for line in Path('PORTAL.jsonl').read_text().splitlines()]
    print(json.dumps(check(p),sort_keys=True))
