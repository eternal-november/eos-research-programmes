"""Read-only paired receipt types at one actual shared-route holder."""
import sys,json
keys={b'\x07\x0c\x01',b'\x09\x0c\x01'}
have=set()
for line in sys.stdin:
    x=json.loads(line)
    if x:
        raw=bytes.fromhex(x)
        if len(raw)==6 and raw[:1]==b'\x01' and raw[1:4] in keys and raw[4]==0:
            have.add(raw[1:4])
    print(json.dumps(len(have)==len(keys)),flush=True)
