"""One selector process, predeclared table bundle; no simulator or proof code imported."""
from episode import Cursor, Reject, require
from dataclasses import dataclass
import sys,json

def immutable(v):
    return tuple(map(immutable,v)) if type(v) is list else v

class Installed:
    def __init__(self,bundle):
        self.images={name:(raw.encode(),digest) for name,(raw,digest) in bundle.items()}
        assert set(self.images)=={"yard","brake"}
        # Check both images before any mission is selected.
        for raw,digest in self.images.values():Cursor.load(raw,digest)
        self.live={}
    def handle(self,command,*args):
        if command=="open":
            run,scope=args
            require(run not in self.live and scope in self.images,"invalid opened scope")
            self.live[run]=Cursor.load(*self.images[scope])
            return None
        run,*rest=args
        require(run in self.live,"unknown running context")
        c=self.live[run]
        if command=="act":
            cut,=rest
            return c.action(cut)
        if command=="observe":
            cut,value=rest
            c.cross(cut,immutable(value))
            return None
        if command=="close":
            require(not rest,"invalid close")
            del self.live[run]
            return None
        raise Reject("unsupported operation")

def reply(v):print(json.dumps(v),flush=True)
def main():
    state=Installed(json.loads(next(sys.stdin)))
    reply(["ready"])
    for line in sys.stdin:
        try:v=state.handle(*json.loads(line))
        except Reject as e:reply(["refused",str(e)])
        else:reply(["accepted",v])
if __name__=="__main__":main()
