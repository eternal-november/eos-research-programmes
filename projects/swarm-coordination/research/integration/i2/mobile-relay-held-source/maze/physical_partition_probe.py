from local_family_policy_probe import *

def links(k,poses,post): 
    box=MAZES[k].boxes+((panel(PANEL),) if post else ())
    def live(a,b):
        p,q=poses[a],poses[b]
        return sum((x-y)**2 for x,y in zip(xy(p),xy(q)))<=25 and not block(p,q,box,Q(0)) and (p,q) not in (LOSS,LOSS[::-1])
    es={(a,b) for a,b in combinations(sorted(poses),2) if live(a,b)}
    groups=[]
    un=set(poses)
    while un:
        S={min(un)}
        while True:
            R=S|{x for x in un if any((min(x,y),max(x,y)) in es for y in S)}
            if R==S:break
            S=R
        groups.append(frozenset(S));un-=S
    return es,tuple(groups)

def lay_out(actual):
    H=((2,False),(2,True));k,may=actual
    plan=family_solve(8,14,H)
    p=A;stage=False;t=0;b=B;path=[]
    while True:
        poses={"head":A,"support":(0,1),"carrier":p,"receiver":b,"diagnostic":(4,3)}
        es,parts=links(k,poses,stage)
        path.append((t,p,stage,es,parts))
        assert not any({"head","receiver"}<=s for s in parts)
        assert ("diagnostic","receiver") in es
        if not plan:break
        (a,q,clock,*z),=plan;assert clock==t
        if a=="try":
            ok=visible(k,p,b,True);assert ("carrier","receiver") in es if ok else True
            stage=ok;plan=z[0 if ok else 1]
        else:
            assert a=="walk";p=q;plan=z[0]
        if t==0 and may:b=F
        t+=1
    assert stage and p==A
    return path

if __name__=="__main__":
 for may in (False,True):
    tape=lay_out((2,may))
    print(may,len(tape),sum(not any({"carrier","head"}<=f for f in e[4]) for e in tape))
