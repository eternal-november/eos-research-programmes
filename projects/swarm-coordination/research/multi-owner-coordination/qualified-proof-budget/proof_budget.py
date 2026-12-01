"""Proof alternatives competing with a live receiver budget; civil offline replay."""
from itertools import product, permutations
from collections import Counter
from radio_io import Radio

WHO=("Side","Private")
def simulate(elig,loads,thresholds,order,send=3):
    tx=[0]*len(order); rx=0
    for i in order:
        if elig & send & (1<<i) and loads[i]+1<=thresholds[i]:
            tx[i]=1
            if rx+1<=thresholds[i]:rx+=1
    return bool(rx),rx<2,tuple(tx),rx

def finite():
    count=0
    for n in (2,3):
        universe=range(1,1<<n)
        ss=[tuple(e for i,e in enumerate(universe) if j & 1<<i)
            for j in range(1,1<<len(universe))]
        for loads in product((0,1),repeat=n):
            heavy=sum((b<<i) for i,b in enumerate(loads))
            perms=list(permutations(range(n)))
            for chosen in range(1,1<<n):
                realizable_sets=[]
                # Native algebra leaves independent late byte when proof RX<=1.
                for order,thresholds in product(perms,product((1,2),repeat=n)):
                    served=set()
                    for e in universe:
                        proof,old,*_=simulate(e,loads,thresholds,order,chosen)
                        if proof and old:served.add(e)
                    if served:realizable_sets.append(frozenset(served))
                maximal={x for x in realizable_sets if not any(x<y for y in realizable_sets)}
                for grade in ss:
                    expected=all((e&chosen) and (e&chosen&heavy).bit_count()<=1 for e in grade)
                    # Allowing a low setting to fail TX intentionally is an
                    # alternative implicit commission decision. For the exact
                    # selected-set test, require all selected senders to be able.
                    exact=any(all(simulate(e,loads,tuple(a+1 for a in loads),o,chosen)[:2]
                                  ==(True,True) for e in grade) for o in perms)
                    if expected!=exact: raise AssertionError((n,loads,chosen,grade))
                    # Across arbitrary configs, a latent zero TX-cap can be
                    # treated as not commissioning that sender. Check it never
                    # exceeds the union of possible subsets' exact predicates.
                    if any(set(grade)<=m for m in maximal):
                        assert any(all((e&p) and (e&p&heavy).bit_count()<=1 for e in grade)
                                   for p in range(1,1<<n) if p & chosen == p)
                    count+=1
    return count

def run_native(loads,thresholds,order,elig,x,y,s):
    r=Radio(2,*thresholds)
    try:
        old_views=[]; closure=[]
        for i,b in enumerate(WHO):
            old=r.send(("0.125","1.25")[i],b,"B",bytes((90+2*i+(x,y)[i],)),off=bool(elig&1<<i))
            assert (old[2] is None)==bool(elig&1<<i)
            old_views.append(old[2]);closure.append(old[2] is None)
        for i,b in enumerate(WHO):
            if loads[i]:
                packet=bytes((80+i,))
                assert r.send(("2.5","2.625")[i],b,("C","Surface2")[i],packet)[2]==packet
        proof=rx=0
        paid=[0,0]
        for k,i in enumerate(order):
            if closure[i]:
                witness=bytes((65+i,))
                a=r.send(("2.875","3.0")[k],WHO[i],"A",witness)
                paid[i]=a[0]
                if a[2] is not None: assert a[2]==witness
                proof|=a[2] is not None
                rx+=a[1]
        exact=bytes((96+(x^y^s),))
        out=r.send("3.125","A","B",exact)[2] if proof else None
        assert out==(exact if proof else None)
        # A fixed old duty to A matures after the proof slots.
        maint=r.send("3.25","P","A",b"D")[2]
        assert maint==(b"D" if rx<2 else None)
        assert (bool(out),bool(maint),tuple(paid),rx)==simulate(elig,loads,thresholds,order)
        shapes=tuple(((u,v,t,len(bytes.fromhex(m))),f[:2]) for call,f in r.tape
                     for t,u,v,m,_,_ in (call.split(),))
        return tuple(old_views),out,shapes
    finally:
        r.close()

def native():
    cases=0
    for loads,thresholds,order,elig in product(product((0,1),repeat=2),
            product((1,2),repeat=2), ((0,1),(1,0)), range(4)):
        views=[Counter(),Counter()]
        for x,y,s in product((0,1),repeat=3):
            views[s][run_native(loads,thresholds,order,elig,x,y,s)]+=1
            cases+=1
        assert views[0]==views[1]
    return cases

if __name__=="__main__":
    print(finite(),"qualified menu/overlap controls")
    print(native(),"native traces with exact proof availability and earlier work")
    print("One costly sender: put it first. Two costly senders: singleton plus overlap family impossible.")
