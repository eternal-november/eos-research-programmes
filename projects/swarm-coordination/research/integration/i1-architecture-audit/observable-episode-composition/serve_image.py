"""An observation-only dispatch process. Input is the installed image and source receipts."""
import json,sys
from episode import Cursor,Reject

def immutable(x):
    return tuple(immutable(y) for y in x) if type(x) is list else x

def main():
    text,digest=json.loads(next(sys.stdin))
    cursor=Cursor.load(text.encode(),digest)
    print(json.dumps(["ready"]),flush=True)
    for line in sys.stdin:
        command,cut,*rest=json.loads(line)
        try:
            if command=="select" and not rest:
                r=cursor.action(cut)
            elif command=="observe" and len(rest)==1:
                cursor.cross(cut,immutable(rest[0]));r=None
            else:raise Reject("unsupported message")
        except Reject as e:
            print(json.dumps(["refused",str(e)]),flush=True)
        else:
            print(json.dumps(["accepted",r]),flush=True)
if __name__=="__main__":main()
