"""An actual initially authorized local primary, never receives its reply."""
import json,sys
source=int(sys.argv[1])
assert source in (7,9)
print(json.dumps(['attempt',source,12,1]),flush=True)
# The fault tape kills this process at the declared earlier effect cut.
if sys.stdin.readline():
    raise AssertionError('the old primary should not regain a reply')
