import json,os,sys
from handshake import Consumer
if __name__=='__main__':
    c=Consumer(sys.argv[1])
    r=c.consume()
    if r=='admitted' and sys.argv[2]=='crash': os._exit(73)
    print(json.dumps(r))
