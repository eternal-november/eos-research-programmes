"""An old negative and an unqualified second cue are not use-time permission."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sys
driver=Path(__file__).with_name('dispatch.py').resolve()

def actual(certificate):
    asks=[['stage','move','scoped'],['observe',['30',certificate]],['resume']]
    with TemporaryDirectory() as root:
        p=run([sys.executable,'-I',str(driver),'49/16','29/8'],
              input=''.join(json.dumps(a)+'\n' for a in asks),cwd=root,
              text=True,capture_output=True,check=True)
    return json.loads(p.stdout.splitlines()[-1])[0]

rows=[
    (['P',1,'3','29/8','85'],'A'), # inclusive through the actual use
    (['P',1,'3','57/16','85'],None), # still true at decision; expires before use
    (['P',1,'25/8','29/8','85'],None), # after the fixed decision
    (['P',0,'3','29/8','85'],None), # another source occurrence
    (['P',1,'3','29/8','86'],'B'),
    (None,None),
]
for binding,expected in rows:assert actual(binding)==expected
