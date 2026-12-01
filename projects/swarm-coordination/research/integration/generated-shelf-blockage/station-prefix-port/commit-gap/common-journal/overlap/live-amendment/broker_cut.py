"""Independent native charge check for the installed auxiliary use slot."""
from pathlib import Path
import sys,json
from contextlib import closing
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from radio_io import Radio

raw=bytes.fromhex('53070c010201')
def trial(grant_time,receiver,prior,want):
 with closing(Radio(6)) as r:
  if prior:
   assert r.send('2.375','J','Surface2',raw)[2]==raw
  grant=r.send(grant_time,'C',receiver,b'e')
  result=r.send('3.625','J',receiver,raw)
  assert (grant[2] is not None,result[2] is not None)==want
  return [grant[0],grant[1],result[0],result[1]]
for name,c,receiver,prior,expected in [
 ('independent-earlier','2.5','Private',True,(True,True)),
 ('independent-exact-one','2.625','Private',True,(True,False)),
 ('same-account','2.5','Surface2',True,(False,True))]:
 print(json.dumps([name,trial(c,receiver,prior,expected)]))
