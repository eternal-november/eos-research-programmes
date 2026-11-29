"""Strong direct exact comparison for unacknowledged single-cut coding."""
from itertools import product

def outputs(script,L=1):
    # Each script occupies two fixed ordered opportunities. "-" is idle.
    # At most L actual emissions can be observed as idle.
    R=set()
    for lost in product((False,True),repeat=2):
        if sum(z and script[i]!="-" for i,z in enumerate(lost))<=L:
            R.add(tuple("-" if z else script[i] for i,z in enumerate(lost)))
    return R

def count(s):
    return sum(x!="-" for x in s)

def main():
    C=list(product(("-","a","b"),repeat=2))
    diag=[]
    for a,b in product(C,repeat=2):
        if not (outputs(a)&outputs(b)):
            diag.append(max(count(a),count(b)))
    assert min(diag)==2
    assert outputs(("-","-")).isdisjoint(outputs(("a","a")))
    assert all(outputs(a)&outputs(b) for a,b in product(C,repeat=2) if max(count(a),count(b))<=1)
    print("81 exact direct two-slot codes with up to one deletion: minimum worst-case attempts two")
if __name__=="__main__":main()
