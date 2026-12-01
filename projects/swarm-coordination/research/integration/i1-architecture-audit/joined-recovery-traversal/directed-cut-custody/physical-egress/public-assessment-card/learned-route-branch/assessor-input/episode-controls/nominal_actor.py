"""Original authority only; cannot resubmit or invent the writer's result."""
import json,sys
source=int(sys.argv[1])
assert source in (7,9)
print(json.dumps(['attempt',source,12,1]),flush=True)
reply=bytes.fromhex(json.loads(sys.stdin.readline()))
assert len(reply)==6 and reply[:5]==bytes([1,source,12,1,0])
print(json.dumps(reply.hex()),flush=True)
