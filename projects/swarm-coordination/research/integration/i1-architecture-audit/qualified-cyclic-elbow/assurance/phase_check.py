from contract import compile
from episode import Cursor,serialized,Reject

def reject(fn,*args):
    try:fn(*args)
    except Reject:return
    raise AssertionError("out-of-scope cut or field accepted")

i=compile()
c=Cursor.load(serialized(i.scope,i.nodes),i.digest)
assert c.action(0)=="offer"
c.cross(1,("offer",True,11))
assert c.action(1)=="stage"
reject(c.action,2) # phase one still outstanding
reject(c.cross,2,("pad",False,True,True))  # after stage, no actual pad witness
reject(c.cross,2,("pad",True,1,True))  # no truthy integer alias
c.cross(2,("pad",True,True,True))
assert c.action(2)=="exchange-now"
print("A qualified current pad is required at the actual cut; typed false or absent evidence is rejected.")
