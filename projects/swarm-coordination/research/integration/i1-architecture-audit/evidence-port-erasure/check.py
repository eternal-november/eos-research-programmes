"""Pure evidence projection; source histories and answer obligations stay fixed."""
from itertools import product
from collections import defaultdict

def raw(rows,keep):
    seen={}
    for code,context,obs,answer in rows:
        k=(code,context,obs & keep)
        if seen.setdefault(k,answer)!=answer:return False
    return True

def minimal(masks):
    keep=[]
    for d in sorted(set(masks),key=lambda d:(d.bit_count(),d)):
        if not any(d & a==a for a in keep):keep.append(d)
    return tuple(keep)

def compile_needs(rows):
    profiles=defaultdict(lambda:defaultdict(set))
    for code,context,obs,answer in rows:
        profiles[code,context][answer].add(obs)
    out=set()
    for supports in profiles.values():
        for a,b in product(supports,supports):
            if a!=b:
                out.update(i^j for i,j in product(supports[a],supports[b]))
    return minimal(out)

def guard(needs,keep):
    return all(need&keep for need in needs)

# Exhaustive same-input comparison for a fixed code/context and two answers.
values=tuple(tuple(i for i in range(8) if mask>>i&1) for mask in range(1,256))
n=0
for sx,sy in product(values,repeat=2):
    rows=[(0,'cut',x,False) for x in sx]+[(0,'cut',y,True) for y in sy]
    needs=compile_needs(rows)
    for k in range(8):
        assert guard(needs,k)==raw(rows,k)
        n+=1
assert n==520200

# Reuse #974's qualified bookend output sets, encoding the gap as a categorical port.
# Equality of port value, not Hamming distance of the category encoding, determines
# integrity. Expand to a mask with one-hot bit and collapse all of them together.
retained_gap_mask=15
vals=[(1,-4,False),(2,-2,False),(4,2,True),(8,4,True)]
# This direct code uses binary bits, which is fine here only because the sole
# observation is kept or erased as a whole, never bitwise.
packed=[(0,'old result at terminal',i,b) for i,_,b in vals]
with_archive=[(int(b),key,i,b) for _,key,i,b in packed]
assert raw(packed,retained_gap_mask)
assert not raw(packed,0)
assert raw(with_archive,0)
for rows in (packed,with_archive):
    for k in (0,retained_gap_mask):
        assert raw(rows,k)==guard(compile_needs(rows),k)
print(n,'pure-projection checks against the direct full-row guard')
print('bookend: keep gap or preserve the distinguishable archive bit')
