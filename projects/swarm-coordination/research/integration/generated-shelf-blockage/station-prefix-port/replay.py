"""Add one independent receipt source to the pinned, unchanged movement and order laws."""
from pathlib import Path
import sys,json
from tempfile import TemporaryDirectory
from contextlib import contextmanager
from collections import Counter
from unittest.mock import patch
import station_wire
ROOT=Path(sys.argv[1]).resolve(); RADIO=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(ROOT/'generated-shelf-blockage/ordered-prefix'))
import prefix_source

def add_receipt(src):
 def sub(old,new):
  nonlocal src
  assert src.count(old)==1,old
  src=src.replace(old,new)
 sub('import os,types','import os,types\nimport station_wire,suffix_cover')
 sub('            orig(r)','''            if arm=='retain':
                assert station_wire.CURRENT.authorize(w.get_total_steps(),epochs,prefix,inv)
            orig(r)
            if arm=='retain':
                assert station_wire.CURRENT.commit(w.get_total_steps(),epochs,a,prefix,inv)==len(prefix)+len(inv)''')
 sub('''        pending.clear()
        aa=s._order_robots_assignment.get(0,[])
'''.rstrip()+"[:]",'''        aa=s._order_robots_assignment.get(0,[])[:]
        cut=w.get_total_steps()
        rank=None
        if station_wire.CURRENT is not None and arm=='retain' and epochs:
            if not aa or not any(w._robots[a].battery_faulted_critical for a in aa):
                pending.clear()
                return
            rank=station_wire.CURRENT.offer(cut)
            if rank is None:return # preserve all currently commissioned work
        if station_wire.CURRENT is not None and arm=='retain':
            # The first repair is before any native station write. Its zero
            # prefix is a supplied setup fact, not queried over a hidden port.
            offered=rank if rank is not None else 0
            ack=station_wire.CURRENT.rotate(cut,epochs,offered)
            if ack is None:return
            assert ack==[epochs+1,offered]
        pending.clear()''')
 # Rank is consumed in only one place. The plant's existing effect guard
 # may still use its own authoritative inventory and granted role.
 sub('''        pre=stock[goal].report_inventory_item_names()
        assert pre==EXPECTED[:len(pre)]''','''        pre=(EXPECTED[:rank] if rank is not None
             else stock[goal].report_inventory_item_names())
        assert pre==EXPECTED[:len(pre)]''')
 sub("        try:w.step()","""        try:
            w.step()
            if pending and t in station_wire.CURRENT.recheck:
                s.schedule(t)""")
 return src

def build():
 old=prefix_source.pilot.with_notices.instrument
 # Prior notice shim checks for the exact wrapper preimage of try:w.step().
 # Inject retry only after the original instrumentation has been compiled.
 # Instead use an extension at the only end-of-step position check,
 # which occurs after original notice processing.
 def inst(src):
  a=add_receipt(src)
  a=a.replace("""        try:
            w.step()
            if pending and t in station_wire.CURRENT.recheck:
                s.schedule(t)""", """        try:w.step()""")
  start='        segments=[]; i=0; e=0'
  marker='        s._order_robots_assignment[0]=list(dict.fromkeys(a for a,_,_ in segments))'
  assert a.count(start)==a.count(marker)==1
  lo,hi=a.index(start),a.index(marker,a.index(start))
  independent="""        if station_wire.CURRENT.arm=='literal':
            segments=suffix_cover.choose(left,kept,empty)
            if segments is None:raise Halt()
        else:
"""
  a=a[:lo]+independent+''.join('    '+line if line.strip() else line for line in a[lo:hi].splitlines(True))+a[hi:]
  a=a.replace('        pos=[r.get_position()',"""        if pending and t in station_wire.CURRENT.recheck:
            s.schedule(t)
        pos=[r.get_position()""")
  return old(a)
 with patch.object(prefix_source.pilot.with_notices,'instrument',inst):
  return prefix_source.sources(True)

def main():
 runner=build()
 for lag in (25,26,27):
  modes=('fresh','busy','retry','stale-then-fresh','erased')
  if lag>=26:modes+=station_wire.PIGGY
  for mode in modes:
   variants=[]
   for comparator in ('scoped','literal'):
    with TemporaryDirectory() as t,station_wire.plugged(t,RADIO,19+lag,mode,comparator) as e:
     r=runner['withdrawn'](0,'retain',lag,True,(0,0))
     all_receipts=e.rpc('audit',200)
     phase=e.rpc('grants',200)
     e.owed(201)
     actual_prefix=[x['itemName'] for _,x in r['events'] if x['command']=='ITEMGAINED' and x.get('objName','').startswith('goal')]
     committed=[]
     for rank,tick,actor,old,raw in all_receipts[1:]:
      assert old==len(committed)
      committed.extend(json.loads(raw))
      assert len(committed)==rank
     assert actual_prefix==r['landed']==committed
     assert r['first']==(19,'robot0') and r['second']==(19+lag,'robot1')
     assert r['result'] in ('completed','budget') and not r['reject']
     variants.append(dict(lag=lag,mode=mode,finish=r['finish'],picks=r['picks_after'],
         landed=r['landed'],receipts=all_receipts,wire=e.tape,grants=phase,writer_refusals=e.refused,recovered=e.recovered,
         suppliers=[(cut,generation,assign) for cut,generation,assign in r['repairs']],
         radio=[(raw,[z[0],z[1],z[2].hex() if z[2] else None,z[3],z[4]]) for raw,z in e.radio.tape]))
   assert variants[0]==variants[1],(lag,mode)
   print(json.dumps(variants[0],sort_keys=True),flush=True)
if __name__=='__main__':main()
