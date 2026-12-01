"""An installed common effect journal across a native cave contact handoff."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import contextmanager,closing
from subprocess import Popen,PIPE
from fractions import Fraction as Q
import json,sys,os,sqlite3
from scope_source import plant

ROOT=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(ROOT))
import evaluate_four as assessor

HERE=Path(__file__).resolve().parent
FRAME='53070c010201'
# Typed local observations: exact persisted frame or 'absent', and whether
# further admissible consumption by the old endpoint has been fenced.
BOOK=json.dumps(dict(role='cave-custody',done=1,arity=2,clock='rational',
      steps=[[0,1,[FRAME],['absent',True],[FRAME,{'field':'ignored'}]]]),sort_keys=True)

@contextmanager
def writer(dir,arm):
 dir.mkdir()
 def start():return Popen([sys.executable,'-I',str(HERE/'effect_actor.py'),BOOK,arm],
                        cwd=dir,stdin=PIPE,stdout=PIPE,text=True)
 box=[start()]
 def ask(op,t,*a):
  proc=box[0]
  print(json.dumps([op,str(t),*a]),file=proc.stdin,flush=True)
  line=proc.stdout.readline()
  if op in ('cut-loss','amend-and-exit'):
   assert line==''
   proc.stdin.close();proc.stdout.close();assert proc.wait(timeout=5)==(19 if op=='cut-loss' else 21)
   box[0]=start()
   return None
  assert line
  return json.loads(line)
 try:yield ask
 finally:
  p=box[0]
  p.stdin.close();p.stdout.close();assert p.wait(timeout=5)==0

def retained(path):
 with closing(sqlite3.connect(f'file:{path.as_posix()}?mode=ro',uri=True)) as p:
  row=p.execute('select wire from report where key=7').fetchone()
  return row[0] if row else 'absent'

@contextmanager
def mailbox(path):
 """Origin receive callback supplies old bytes and an actual terminal disposition."""
 with closing(sqlite3.connect(path)) as c:
  with c:
   c.execute('create table m(k int primary key,state text,body text)')
   c.execute('insert into m values(0,?,?)',('empty',None))
  def post(body):
   with c:
    assert body==FRAME and c.execute('update m set state=?,body=? where state=?',
                                     ('ready',body,'empty')).rowcount==1
  def take(effect):
   with c:
    row=c.execute('select state,body from m').fetchone()
    assert row==('ready',FRAME)
    assert effect('J',row[1])==FRAME
    c.execute('update m set state=?,body=?',('consumed',None))
  def close_no_effect():
   with c:
    assert c.execute('update m set state=?,body=? where state=?',
                     ('retired',None,'ready')).rowcount==1
  def read():return c.execute('select state from m').fetchone()[0]
  yield post,take,close_no_effect,read

def install_tail(a,scenario,arm,records):
 def wrap(root,case,motion_kind,pick,allocate,expected):
  _,broken,there,back,outage,has_relay,stale,return_limit=case
  assert broken and has_relay and not stale
  def run(r,common,opened,_):
   assert opened and common('read')==(0,1,3,4)
   wire=a.maps.wire
   alias=lambda t:str(float(Q(t)))
   assert wire(r,'14.25','B','Far','58')=='58'
   n,ray,walk=a.maps.realized_move('out',there,True,None,motion_kind,7)
   assert n is not None
   t=Q(21+n);assert t>=outage
   first=t+Q(9,8)
   reached=selected=oldtake=None
   with a.relay.ledger(root/'surface','B') as settlement,         plant(root/'support',back,t+Q(7,4)) as scope, writer(root/'effect',arm) as mark, mailbox(root/'inbox.sqlite') as inbox:
    kit=mark('identity',t)
    assert settlement('J',wire(r,alias(t),'J','B',FRAME,True)) is None
    now=scope('read',t)
    local=a.maps.read(a.maps.SITE,a.maps.support[now])
    selected=pick(local,('A','Surface2'),motion_kind)
    other,=set(('A','Surface2'))-{selected}
    assert selected and a.strong.visible(a.maps.support[back],selected)
    assert wire(r,alias(t+Q(1,16)),'P',selected,'62')=='62'
    # Prepared receiver scope for either next contact; exercising this
    # grant requires old absence and the actual local opposite ray.
    assert wire(r,alias(t+Q(1,4)),'P',other,'62')=='62'
    assert scope('lease',t,first)==[back,str(first)]
    assert scope('replace',t+Q(1,2),1-back)=='defer'
    assert scope('read',first)==back
    assert mark('stage',first,0,selected,0,[FRAME])
    oldroot=root/'old-custody'
    with a.relay.ledger(oldroot,selected) as oldtake:
     assert oldtake('J',None) is None
     body=wire(r,alias(first),'J',selected,FRAME)
     assert body==FRAME
     post,consume,retire,state=inbox
     post(body)
     if scenario in ('after','after-lost','forward-lost'):consume(oldtake)
     elif scenario in ('before','before-lost'):retire()
     else:assert scenario=='queued' and state()=='ready'
     record=mark('inspect',first)
     assert record==[0,0,[0,str(first),selected,0,json.dumps([FRAME])]]
     mark('cut-loss',first)
     assert mark('inspect',first)==record
     assert mark('identity',first)==kit
     changed=scope('read',t+Q(5,4));assert changed==1-back
     witness=[]
     def observed(at,mask=False):
      have=retained(oldroot/'receipt.sqlite')
      definitive=state()=='retired'
      actual=[have,definitive]
      received=[None,None] if mask else actual
      out=mark('reconcile',at,*received)
      witness.append([str(at),actual,out])
      return out
     result=observed(t+Q(3,2),scenario in ('before-lost','after-lost'))
     proofcut=t+Q(13,8)
     if scenario=='queued':
      assert result is None and state()=='ready'
      # The old already delivered mailbox remains allowed to land even
      # after the new contact exists. A null stored row was not negative.
      consume(oldtake)
      result=observed(t+Q(7,4))
      proofcut=t+Q(15,8)
     payload=None
     effective=selected
     if result is not None:
      proof='31' if result==['landed',1] else '30'
      # Independent operations link, not the now-invalid site-to-old-custody ray.
      original=wire(r,alias(proofcut),selected,'P',proof)
      assert original==proof
      frame=wire(r,alias(proofcut+Q(1,16)),'P','J',original,scenario=='forward-lost')
      assert (frame is None)==(scenario=='forward-lost')
      if frame=='31':
       payload=retained(oldroot/'receipt.sqlite')
       assert payload==FRAME
      elif frame=='30':
       assert scenario=='before' and result==['absent',0] and state()=='retired'
       when=t+Q(19,8)
       true_scope=scope('read',when)
       here=a.maps.read(a.maps.SITE,a.maps.support[true_scope])
       effective=pick(here,('A','Surface2'),motion_kind)
       assert effective==other and a.strong.visible(a.maps.support[true_scope],effective)
       assert mark('rotate',when,0,0)==[1,0]
       assert mark('stage',when,1,effective,0,[FRAME])
       with a.relay.ledger(root/'new-custody',effective) as retry:
        payload=retry('J',wire(r,alias(when),'J',effective,FRAME))
        assert payload==FRAME and mark('ack',when,1,effective,0,[FRAME])==['landed',1]
      if payload is not None:
       # A forwarding sender needs the prior one-byte status to age out.
       slots=(alias(t+3),alias(t+Q(25,8)))
       slot=allocate(slots,())
       assert slot and Q(slot)<=31
       actual=settlement(effective,wire(r,slot,effective,'B',payload))
       assert actual==FRAME
       reached=Q(slot)
     else:
      assert mark('rotate',t+2,0,0) is None
     traces=mark('audit',t+Q(25,8))
     records.append(dict(cut=str(t),old=selected,new=other,job=record,observer=witness,
         journal=traces,old_native=retained(oldroot/'receipt.sqlite'),
         alternate_used=effective!=selected,scope=scope('audit'),code=kit[2]))
   nw,_,_=a.maps.realized_move('return',changed,True,None,motion_kind,return_limit)
   if nw is not None:assert wire(r,34+nw,'J','Side','59')=='59'
   invalid=any(a.maps.w.edge(x,y) not in a.maps.support[changed][1] for x,y in zip(walk,walk[1:]))
   answer=(n,t,False,selected,bool(payload),reached,nw,invalid)
   expected.append(answer)
   return answer
  return run
 return wrap

def main():
 card,case=map(lambda p:assessor.read(Path(p).resolve()),sys.argv[2:4])
 mode=sys.argv[4]
 with TemporaryDirectory() as d:
  for key,env in [('map','CIVIL_MAP_SUPPORT_CARD'),('relays','CIVIL_RELAY_CARD')]:
   p=Path(d)/(key+'.json');p.write_text(json.dumps(card[key],sort_keys=True));os.environ[env]=str(p)
  import attribution as a
  normalized=assessor.vector(case)
  assessor.public_preflight(normalized[1])
  allrows=[]
  for arm in assessor.ARMS:
   for method in ('scoped','literal'):
    record=[]
    a.tail=install_tail(a,mode,method,record)
    v=assessor.run_arm(arm,normalized)
    assert len(record)==1
    allrows.append(dict(method=method,**v,**record[0]))
 print(json.dumps(dict(case=Path(sys.argv[3]).name,mode=mode,runs=allrows),sort_keys=True))
if __name__=='__main__':main()
