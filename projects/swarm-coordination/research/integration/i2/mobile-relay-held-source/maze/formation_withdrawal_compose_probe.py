"""Development: compile per-owner withdrawal witnesses before a split."""
from itertools import product,combinations
from random import Random
from formation_row_withdrawal import summary

def produce(rows,h,k):
    return {z:tuple(summary(frozenset(key for key,load in seq.items() if load>=i),k)
                    for i in range(h+2)) for z,seq in rows.items()}

def exists(archive,d):
    return archive is None or bool(archive-d)

def check_joint(A,B,da,db,h):
    # A zero-quota witness is still a real surviving slot, not a free
    # witness. Empty / no remaining phase matters to the interface.
    return any(exists(A[z][i],da) and exists(B[z][h+1-i],db)
               for z in A.keys()&B.keys() for i in range(h+2))

def exhaustive(a,b,da,db,h):
    return any(x+y>h for z in a.keys()&b.keys()
               for i,x in a[z].items() for j,y in b[z].items()
               if i not in da and j not in db)

def main():
    r=Random(44);n=0
    for _ in range(144):
        def rows():return {z:{(z,i):r.randrange(5) for i in range(r.randrange(1,4))} for z in range(2)}
        a,b=rows(),rows()
        def changes(q):
            ids=[k for x in q.values() for k in x]
            return [frozenset(keys) for k in range(3) for keys in combinations(ids,k)]
        for h in range(6):
            A,B=produce(a,h,2),produce(b,h,2)
            for da,db in product(changes(a),changes(b)):
                assert check_joint(A,B,da,db,h)==exhaustive(a,b,da,db,h)
                n+=1
    empty=produce({0:{'withdraw':0}},1,1)
    heavy=produce({0:{'survives':3}},1,1)
    assert check_joint(empty,heavy,frozenset(),frozenset(),1)
    assert not check_joint(empty,heavy,{'withdraw'},frozenset(),1)
    print(n,'exact factored deletion controls; even zero quota must have a surviving phase row')
if __name__=='__main__':main()
