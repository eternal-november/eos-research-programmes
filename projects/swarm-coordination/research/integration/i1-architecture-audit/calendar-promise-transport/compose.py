"""Compile an update against the commitments the supplier cannot rule out."""
from itertools import product
DEADLINE = 8
OFFSETS = (0,1,2)
def tail_on_supplier_clock(entry,offset,busy):
    first = entry+offset
    return first+2+int(first < busy <= first+2)

def compare(entries,slots,offsets=OFFSETS,deadline=DEADLINE):
    """Classification also includes a source-row witness for rejection."""
    return compare_rows(tuple(product(entries,offsets)),slots,deadline)

def compare_rows(primitives,slots,deadline=DEADLINE):
    out = {}
    for slot in slots:
        rows = [(tail_on_supplier_clock(e,o,slot),e,o) for e,o in primitives]
        worst=max(rows,default=(0,None,None))
        out[slot]=worst
    chosen=max((slot for slot,v in out.items() if v[0]<=deadline),default=None)
    return chosen,out
