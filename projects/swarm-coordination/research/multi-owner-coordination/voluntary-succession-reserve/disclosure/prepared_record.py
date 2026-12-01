"""Simulation preparation registrar, enrolled before the later holder chooses."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from protocol import pack,OLD
source,remaining,authority=sys.argv[1:]
assert source in ('A','Side')
# The configured preparation law supplies the exact remaining effort.
# This is a modeled independent measurement, not an elicited private type.
stance=5-int(remaining)
assert stance in (2,5)
for row in sys.stdin:
    op,dst=json.loads(row)
    assert op=='qualified disclosure'
    print(json.dumps(pack(0x62,OLD,stance) if dst=='J' and authority=='recognized' else None),flush=True)
