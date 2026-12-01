"""Trusted local physical source adapter and actual charged planner receipt."""
import sys,json
from contextlib import contextmanager,closing
from pathlib import Path
from subprocess import Popen,PIPE
CURRENT=None

def short(cut,p):
 assert type(cut) is int and 0<=p<10
 return bytes(((cut%16)*16+p,))

class Tap:
 def __init__(self,launch,radio,arm,outcome,available,at):
  self.launch=launch; self.p=launch();self.radio=radio
  self.at=at;self.arm=arm; self.outcome=outcome;self.available=available
  self.recheck={at+1,at+2} if available=='late' else set()
  self.tape=[];self.done=False;self.before=None;self.writer_refusals=[]
  self.resample=None;self.seen={};self.checked_native=[]
  self.blocked=None;self.local_holds=[]
 def ask(self,*row):
  print(json.dumps(row),file=self.p.stdin,flush=True)
  got=self.p.stdout.readline()
  if not got:raise RuntimeError('source receipt process stopped')
  return json.loads(got)
 def stage(self,t,g,actor,prior,goods):
  return self.ask('stage',t,g,actor,prior,goods)
 def once_lost(self,t,act):
  self.before=self.ask('inspect',t)
  if self.outcome=='after':act()
  print(json.dumps(['cut-loss',t]),file=self.p.stdin,flush=True)
  assert self.p.stdout.readline()==''
  self.p.stdin.close();self.p.stdout.close();assert self.p.wait(timeout=4)==19
  self.p=self.launch()
  assert self.ask('inspect',t)==self.before
  self.done=True
 def native(self,cut,g,a,old,items,orig,observe,inject):
  assert self.stage(cut,g,a,old,items)
  if inject and not self.done:
   self.resample=observe
   self.blocked=a
   self.once_lost(cut,orig)
   return None
  orig()
  return self.ask('ack',cut,g,a,len(old),items)
 def recover(self,cut):
  if cut in self.seen:return self.seen[cut]
  assert self.resample is not None
  cargo,completion=self.resample()
  self.checked_native.append([cut,cargo,completion])
  if self.available=='lost' or (self.available=='late' and cut==self.at):
   cargo=completion=None
  if self.available in ('inventory','reuse','separate'):completion=None
  result=self.ask('reconcile',cut,cargo,completion)
  self.seen[cut]=result
  if result is not None:
   self.resample=None
   if result[0]=='landed':self.blocked=None
  return result
 def rotate(self,cut,epoch,rank):
  out=self.ask('rotate',cut,epoch,rank)
  if out is None:self.writer_refusals.append([cut,epoch,rank])
  else:self.blocked=None
  return out
 def offer(self,cut):
  if any(x['cut']==cut for x in self.tape):return next(x['rank'] for x in self.tape if x['cut']==cut)
  if self.resample is not None:self.recover(cut)
  _,rank=self.ask('read',cut)
  reused=False
  body=None
  if cut==self.at:
   assert self.radio.send(f'{cut}.125','Side','P',b'Q')[2]==b'Q'
   if self.available in ('reuse','separate'):
    assert rank is not None
    exact=b'K'+short(cut,rank)+bytes((4,0))
    result=self.radio.send(f'{cut}.25','B','J',exact)[2]
    assert result==exact
    if self.available=='reuse':
     assert result[0:1]==b'K' and result[2:]==bytes((4,0))
     body=result[1:2]
     reused=True
   else:assert self.radio.send(f'{cut}.25','Far','J',b'AGED')[2]==b'AGED'
  tx=rx=0
  if rank is not None and not reused:
   pkt=short(cut,rank)
   tx,rx,body,*_=self.radio.send(f'{cut}.375','B','J',pkt)
  rank=None
  if body is not None:
   if self.arm=='literal':
    admissible=[i for i in range(10) if short(cut,i)==body]
    assert len(admissible)==1
    rank=admissible[0]
   else:
    slot,value=divmod(body[0],16)
    assert value<=9 and slot==cut%16
    rank=value
  self.tape.append(dict(cut=cut,rank=rank,charged=[tx,rx],reused=reused))
  return rank

@contextmanager
def endpoint(root,transport,items,arm,outcome,available,at,cap=5):
 global CURRENT
 sys.path.insert(0,str(transport.resolve()))
 from radio_io import Radio
 def launch():return Popen([sys.executable,'-I',str(Path(__file__).with_name('gap_actor.py').resolve()),json.dumps(items),arm],
                            cwd=root,stdin=PIPE,stdout=PIPE,text=True)
 with closing(Radio(cap)) as r:
  ctrl=Tap(launch,r,arm,outcome,available,at)
  CURRENT=ctrl
  try:yield ctrl
  finally:
   CURRENT=None
   p=ctrl.p;p.stdin.close();assert p.wait(timeout=5)==0;p.stdout.close()
