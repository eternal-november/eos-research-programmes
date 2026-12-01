"""An actually completed one-batch native order clears the station inventory."""
from tempfile import TemporaryDirectory
from pathlib import Path
from unittest.mock import patch
import json,sys,os,types,random
from gap_wire import endpoint,short
RADIO=Path(sys.argv[1]).resolve()
os.environ.pop('ROBOTSIM_TRANSMIT',None)
module=types.ModuleType('pygad')
def unavailable(*a,**k):raise AssertionError('unexpected genetic scheduler')
module.GA=unavailable;sys.modules['pygad']=module

from mrws.engine.warehouse import Warehouse
from mrws.engine.order_manager import OrderManager
from mrws.models.order import Order
from mrws.io import transport
N=['item9','item8','item7']

def order(self,n,d,sz):
 o=Order([self._item_set[k] for k in N],5,0)
 self._all_orders[0]=o
 self._init_orders.append(o)

def trial(style,effect,quality):
 random.seed(0); events=[]; observed={}; original={}
 def log(raw):
  cut=observed['w'].get_total_steps() if 'w' in observed else 0
  events.append((cut,json.loads(raw)))
 transport.send_message=log
 with patch.object(OrderManager,'generate_orders_uniform',order):
  w=Warehouse('simu/data/whouse7x11.txt',10,3,'multi-robot',[0,0,0,0],True,200)
 observed['w']=w
 a=None
 with TemporaryDirectory() as d,endpoint(d,RADIO,N,style,effect,quality,0) as tap:
  for station in w._order_stations.values():
   old=station.interact
   def native(bot,station=station,old=old):
    assert not tap.done
    here=w.get_total_steps()
    assert station.get_position()==bot.get_position()
    before=station.report_inventory_item_names()
    body=bot.report_inventory_item_names()
    assert before==[] and body==N
    observed['bound']=(station,bot,old,here)
    read=lambda: (station.report_inventory_item_names(),
                    w.get_order_manager().get_order_finish_work_times().get(0,-1))
    print_time=here
    assert tap.native(here,0,bot.get_name(),before,body,lambda:old(bot),read,True) is None
   station.interact=native
  while not tap.done and w.get_total_steps()<95:w.step()
  assert tap.done
  station,bot,old,cut=observed['bound']
  snap=station.report_inventory_item_names()
  mark=w.get_order_manager().get_order_finish_work_times().get(0,-1)
  after=effect=='after'
  assert snap==[] and mark==(cut if after else -1)
  n=len([e for _,e in events if e['command']=='ORDERCOMPLETE'])
  assert n==int(after)
  proof=tap.recover(cut)
  assert bool(proof)==(quality=='both')
  opened=None
  if proof==['absent',0]:
   opened=tap.rotate(cut,0,0)
   assert opened==[1,0]
   # Reopen just the same lawful physical carrier at the actually current
   # station cut after absence and prior generation were both established.
   assert station.get_position()==bot.get_position()
   assert tap.native(cut,1,bot.get_name(),[],N,lambda:old(bot),None,False)==['landed',3]
  elif proof==['landed',3]:
   assert tap.rotate(cut,0,0) is None # old proposed retry remains invalid
  else:
   assert proof is None
   assert tap.rotate(cut,0,0) is None
  status=tap.ask('read',cut)[1]
  older=tap.radio.send(f'{cut}.125','Side','P',b'Q')
  assert older[2]==b'Q'
  report=None
  if status==3:
   got=tap.radio.send(f'{cut}.25','B','J',short(cut,status))
   assert got[2]==short(cut,status)
   report=got[2].hex()
  # Separate request still moves through the original broker in held cases.
  assert tap.radio.send(f'{cut}.375','P','Side',b'S')[2]==b'S'
  journal,history=tap.ask('audit',cut)
  seals=[(t,x['itemName']) for t,x in events
         if x['command']=='ITEMGAINED' and x.get('objName','').startswith('goal')]
  count=sum(x['command']=='ORDERCOMPLETE' for _,x in events)
  assert count==int(after or bool(opened))
  assert seals==([(cut,x) for x in N] if count else [])
  return dict(effect=effect,quality=quality,cut=cut,intent=tap.before,initial_observation=[snap,mark],
              before_repair_effect=n>0,resolution=proof,current=opened,reported=report,physically_completed=count,
              independent=2,landed=seals,history=history,journal=journal)

if __name__=='__main__':
 for a in ('before','after'):
  for q in ('inventory','both','lost'):
   x=trial('scoped',a,q);y=trial('literal',a,q)
   assert x==y
   print(json.dumps(x,sort_keys=True))
