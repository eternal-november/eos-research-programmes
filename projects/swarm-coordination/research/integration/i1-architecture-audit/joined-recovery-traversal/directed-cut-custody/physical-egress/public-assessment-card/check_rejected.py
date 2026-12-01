"""Exercise the real actor entrypoint, not just the validation function."""
import json,os,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from cards import write
ROOT=Path(__file__).resolve().parent
with TemporaryDirectory() as d:
    p=Path(d)/'card.json'
    model=write(p,'kr')
    good=json.loads(p.read_text())
    env={**os.environ,'CIVIL_LAYOUT':'assessor','CIVIL_CARD':str(p),'CIVIL_MODEL':str(model)}
    for bad,reason in (
            ({**good,'realized_panel':1},'card fields'),
            ({**good,'possible_panels':[good['short_edge'],good['possible_panels'][0]]},'does not certify physical'),
            ({**good,'map_sha256':'0'*64},'declared digest')):
        p.write_text(json.dumps(bad))
        c=subprocess.run([sys.executable,'-I',str(ROOT/'typed_actor.py'),'out'],
                         env=env,cwd=ROOT,text=True,input='[true,true,"checked"]\n',
                         capture_output=True)
        assert c.returncode!=0 and not c.stdout and reason in c.stderr,c
print('actor declines hidden-state card, physically unsafe nominal edge, or wrong map digest')
