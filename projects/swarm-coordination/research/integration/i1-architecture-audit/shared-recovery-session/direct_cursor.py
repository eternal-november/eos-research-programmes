"""Ordinary table executor for the same proved transition table, no imported Cursor."""
import hashlib,json,sys
def stamp(x):
    if x is None:return ["none"]
    if type(x) in (str,int,bool):return [type(x).__name__,x]
    if type(x) is list:return ["tuple",*(stamp(y) for y in x)]
    raise ValueError("unknown schema")

image,tag=json.loads(next(sys.stdin))
assert hashlib.sha256(image.encode()).hexdigest()==tag
_,table=json.loads(image)
i=0
pending=False
print('["ready"]',flush=True)
for line in sys.stdin:
    cmd,k,*body=json.loads(line)
    cut,act,arcs=table[i]
    if cmd=="select":
        if type(k) is not int or k!=cut:response=["refused","stale or premature cut"]
        elif pending:response=["refused","already dispatched at this cut"]
        else:
            pending=act!="done";response=["accepted",act]
    elif not pending:response=["refused","no pending command"]
    elif type(k) is not int or k!=cut+1:response=["refused","outcome from wrong cut"]
    else:
        dest=dict(arcs).get(json.dumps(stamp(body[0]),separators=(",",":"),ensure_ascii=True))
        if dest is None:response=["refused","unqualified observation for current cut"]
        else:
            pending=False;i=dest;response=["accepted",None]
    print(json.dumps(response),flush=True)
