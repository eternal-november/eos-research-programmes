"""Run a paired native MRWS effect gap on an earlier committed portion of the order."""
from pathlib import Path
import sys,json
from contextlib import ExitStack
from tempfile import TemporaryDirectory
from unittest.mock import patch
ROOT=Path(sys.argv[1]).resolve();RADIO=Path(sys.argv[2]).resolve();PARENT=Path(sys.argv[3]).resolve()
sys.path.insert(0,str(PARENT))
import gap_wire
sys.modules['station_wire']=gap_wire
import replay as previous
N=[f'item{i}' for i in range(9,0,-1)]

def build():
 orig=previous.add_receipt
 def altered(src):
  src=orig(src)
  a=src.index("            if arm=='retain':\n                assert station_wire.CURRENT.authorize")
  b=src.index("        g.interact=guard",a)
  src=src[:a]+'''            if arm=='retain':
                port=station_wire.CURRENT
                read=lambda: (g.report_inventory_item_names(),
                   w.get_order_manager().get_order_finish_work_times().get(0,-1))
                out=port.native(w.get_total_steps(),epochs,a,prefix,inv,lambda: orig(r),read,
                               w.get_total_steps()==45 and not prefix)
                if out is not None:assert out==['landed',len(prefix)+len(inv)]
            else:orig(r)
''' +src[b:]
  anchor='    w.move_robot_towards_astar_collision_detect=travel'
  assert src.count(anchor)==1
  src=src.replace(anchor,anchor+"""
    native_decision=w.decide_robot_action
    def local_decision(robot):
        source=station_wire.CURRENT
        actor=robot.get_name()
        if source.blocked==actor:
            source.local_holds.append((w.get_total_steps(),actor))
            return
        return native_decision(robot)
    w.decide_robot_action=local_decision""")
  return src
 with patch.object(previous,'add_receipt',altered):
  return previous.build()['withdrawn']

def trial(fn,arm,outcome,available,cap):
 with TemporaryDirectory() as d, gap_wire.endpoint(d,RADIO,N,arm,outcome,available,45,cap) as tap:
  r=fn(0,'retain',26,True,(0,0))
  assert tap.done and r['first']==(19,'robot0') and r['second']==(45,'robot1')
  state=tap.ask('inspect',200)
  journal,events=tap.ask('audit',200)
  assert tap.radio.send('201.875','P','Side',b'S')[2]==b'S'
  actual=[(t,e['itemName']) for t,e in r['events'] if e['command']=='ITEMGAINED' and e.get('objName','').startswith('goal')]
  assert [item for _,item in actual]==r['landed']==N[:len(actual)] and not r['reject']
  assert (3,45) in [(x[0],x[1]) for x in journal] if outcome=='after' and available!='lost' else True
  return dict(outcome=outcome,available=available,cap=cap,finish=r['finish'],picks=r['picks_after'],
              native=actual,state=state,journal=journal,events=events,prepared=tap.before,
              repair=r['repairs'],holds=tap.local_holds,tape=tap.tape,local_observations=tap.checked_native,
              frames=[(s,[v[0],v[1],v[2].hex() if v[2] else None,v[3],v[4]]) for s,v in tap.radio.tape])

def main():
 f=build()
 for status in ('before','after'):
  for avail,cap in [('inventory',5),('both',5),('lost',5),('late',5),('late',4),('inventory',4),('reuse',4),('separate',4)]:
   q=trial(f,'scoped',status,avail,cap)
   d=trial(f,'literal',status,avail,cap)
   assert q==d,(status,avail,cap)
   print(json.dumps(q,sort_keys=True),flush=True)
if __name__=='__main__':main()
