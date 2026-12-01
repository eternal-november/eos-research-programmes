"""Role-scoped interface: repair receives a charged frame, not station memory."""
from contextlib import contextmanager,closing
from pathlib import Path
import json,sys
from subprocess import Popen,PIPE
from itertools import product
CURRENT=None
PIGGY=('current-on-old','past-on-old','foreign-on-old','unguarded-past','separate-current','restart-current')
N=tuple(f'item{i}' for i in range(9,0,-1))

def encode(issue,rank):
 assert type(issue) is type(rank) is int and 0<=rank<=9 and issue>=0
 return bytes((16*(issue%16)+rank,))

def decode(cut,body,mode):
 if body is None:return None
 assert len(body)==1
 if mode=='literal':
  matches=[n for n in range(10) if body==encode(cut,n)]
  return matches[0] if matches else None
 issued,rank=divmod(body[0],16)
 return rank if issued==cut%16 and rank<=9 else None

class Evidence:
 def __init__(self,launch,radio,at,regime,arm):
  self.launch=launch;self.pipe=launch();self.radio=radio;self.at=at;self.regime=regime;self.arm=arm
  self.booked=(at,)
  self.latest=None;self.tape=[];self.local={};self.last=None
  self.recheck={at+1,at+2} if regime in ('retry','stale-then-fresh','busy',*PIGGY) else set()
  self.refused=[];self.recovered=[]
 def rpc(self,*row):
  print(json.dumps(row),file=self.pipe.stdin,flush=True)
  data=self.pipe.stdout.readline()
  if not data:raise RuntimeError('station journal missing')
  return json.loads(data)
 def authorize(self,cut,epoch,old,goods):
  return self.rpc('authorize',cut,epoch,old,goods)
 def commit(self,cut,epoch,actor,old,goods):
  if self.regime!='restart-current' or cut!=45 or old:
   return self.rpc('land',cut,epoch,actor,old,goods)
  args=['land-and-exit',cut,epoch,actor,old,goods]
  print(json.dumps(args),file=self.pipe.stdin,flush=True)
  assert self.pipe.stdout.readline()==''
  self.pipe.stdin.close();self.pipe.stdout.close()
  assert self.pipe.wait(timeout=4)==17
  self.pipe=self.launch()
  exact=self.rpc('audit',cut)[-1]
  assert exact==[len(old)+len(goods),cut,actor,len(old),json.dumps(goods)],exact
  assert self.rpc('grants',cut)[0]==epoch
  self.recovered.append(exact)
  return exact[0]
 def rotate(self,cut,epoch,rank):
  x=self.rpc('rotate',cut,epoch,rank)
  if x is None:self.refused.append([cut,epoch,rank])
  return x
 def owed(self,cut):
  self.service=self.radio.send(f'{cut}.875','P','Side',b'S')
  assert self.service[2]==b'S'

 def offer(self,cut):
  if cut in self.local:return self.local[cut]
  assert self.last is None or cut>self.last
  self.last=cut
  prior=None
  old_exact=None
  if cut==self.at and self.regime in PIGGY:
   selfradio=self.radio.send(f'{cut}.125','Side','P',b'Q')
   assert selfradio[2]==b'Q'
   issue,rank=(self.rpc('historical',cut,44) if self.regime in ('past-on-old','unguarded-past')
                        else self.rpc('read',cut))
   issuer='Far' if self.regime=='foreign-on-old' else 'B'
   commit=encode(issue,rank)
   old_exact=b'K'+commit+bytes((4,0)) # station 4, order 0; declared earlier duty
   result=self.radio.send(f'{cut}.25',issuer,'J',old_exact)
   assert result[2]==old_exact
   admissible=(issuer=='B' and result[2][0:1]==b'K' and result[2][2:]==bytes((4,0)))
   packet=decode(cut,result[2][1:2],self.arm) if admissible else None
   if self.regime=='unguarded-past':packet=result[2][1]%16
   if self.regime=='separate-current':packet=None
   self.tape.append(dict(cut=cut,old_exact=old_exact.hex(),issuer=issuer,admitted=packet,charged=result[:2]))
   if packet is not None:
    self.local[cut]=packet
    return packet
  # Distinct old independent job presented to a real receiver.
  if cut==self.at and self.regime not in PIGGY:
   prev=self.radio.send(f'{cut}.125','Side','P',b'Q')
   assert prev[2]==b'Q'
   prior=self.radio.send(f'{cut}.25','Far','J',b'AGED')
   assert prior[2]==b'AGED'
  # The plant adapter binds this exact phase to the copy it hands its radio
  # writer. Neither read nor current rank is passed directly to the planner.
  actual=self.rpc('read',cut)
  frame=encode(*actual)
  if self.latest is None:self.latest=frame
  if self.regime=='stale-only' or (self.regime=='stale-then-fresh' and cut==self.at+1):
   frame=self.latest
  blocked=self.regime in ('retry','stale-then-fresh','erased') and cut==self.at
  blocked=blocked or self.regime=='erased'
  got=self.radio.send(f'{cut}.375','B','J',frame,blocked)
  self.local[cut]=decode(cut,got[2],self.arm)
  self.tape.append(dict(cut=cut,source=actual,sent=frame.hex(),delivered=got[2].hex() if got[2] else None,
                        admitted=self.local[cut],charged=got[:2]))
  return self.local[cut]

@contextmanager
def plugged(root,transport,at,regime,arm):
 global CURRENT
 sys.path.insert(0,str(transport.resolve()))
 from radio_io import Radio
 d=Path(__file__).with_name('prefix_actor.py')
 capacity=4 if regime in ('busy',*PIGGY) else 5
 def launch():
  return Popen([sys.executable,'-I',str(d.resolve())],cwd=root,stdin=PIPE,stdout=PIPE,text=True)
 with closing(Radio(capacity)) as radio:
  endpoint=Evidence(launch,radio,at,regime,arm)
  CURRENT=endpoint
  try:
   yield endpoint
  finally:
   CURRENT=None
   p=endpoint.pipe
   p.stdin.close();assert p.wait(timeout=4)==0
   p.stdout.close()
