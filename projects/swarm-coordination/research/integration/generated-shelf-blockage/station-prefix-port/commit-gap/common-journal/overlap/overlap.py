"""Actual same-writer companion motion against the old duty's remaining alternatives."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import ExitStack
from fractions import Fraction as Q
from hashlib import sha256
import json,sys,os
import native_helpers as old
from scope_source import plant
FRAME=old.FRAME
M={# (contact changes, possible genuinely absent effects, separate mailbox, actual formerly queued intake)
 'disjoint-guaranteed':(True,False,False,True),
 'same-slot':(False,False,False,True),
 'ambiguous-present':(True,True,False,True),
 'ambiguous-absent':(True,True,False,False),
 'carved-present':(True,True,True,True),
 'carved-absent':(True,True,True,False),
 'observed-present':(True,True,False,True),
 'observed-absent':(True,True,False,False),
}

def tail(a,scenario,method,log):
 changed,uncertain,carved,land=M[scenario]
 # The actual future branch 'land' is used only by the plant event.
 def prepare(root,case,how,pick,alloc,end):
  _,broken,there,back,outage,live,stale,return_limit=case
  assert broken and live and not stale and outage is not None
  def run(bus,prior,opened,_):
   assert opened and prior('read')==(0,1,3,4)
   send=a.maps.wire
   stamp=lambda t:str(float(t))
   assert send(bus,'14.25','B','Far','58')=='58'
   n,_,walk=a.maps.realized_move('out',there,True,None,how,7)
   assert n is not None
   t=Q(21+n)
   first=t+Q(9,8);newcut=t+Q(19,8);retire=t+Q(11,4)
   assert t>=outage
   resolve=reported=ship=None
   with ExitStack() as st:
    surface=st.enter_context(a.relay.ledger(root/'surface','B'))
    scope=st.enter_context(plant(root/'support',back,t+Q(7,4)))
    assert surface('J',send(bus,stamp(t),'J','B',FRAME,True)) is None
    actual=scope('read',t)
    read=a.maps.read(a.maps.SITE,a.maps.support[actual])
    primary=pick(read,('A','Surface2'),how)
    assert primary
    secondary,=set(('A','Surface2'))-{primary}
    # Bind current native role to distinct old and backup receive ledgers.
    # The configured carver delivers a separately scoped receive window at
    # the same legitimately reachable receiver; its receipt row is distinct.
    maybe={'absent','landed'} if uncertain else {'landed'}
    survivors=[[[]]]+([[['fallback']]] if uncertain else [])
    local=dict(job='companion',body=FRAME,offers={'initial':'old-ledger',
       'backup':'separate-custody' if carved else 'fallback'},
       active=['old-ledger'],residual=survivors,outcomes=sorted(maybe),fallback='fallback')
    old.BOOK=json.dumps(dict(role='cave-custody-overlap',done=1,arity=2,clock='rational',
      steps=[[0,1,[FRAME],['absent',True],[FRAME,{'field':'ignored'}]]],fellow=local),sort_keys=True)
    mark=st.enter_context(old.writer(root/'writer',method))
    install=mark('identity',t)
    op,put,close,view=st.enter_context(old.mailbox(root/'mailbox.sqlite'))
    assert send(bus,stamp(t+Q(1,16)),'P',primary,'62')=='62'
    assert send(bus,stamp(t+Q(1,4)),'P',secondary,'62')=='62'
    if changed:
     assert scope('lease',t,first)==[back,str(first)]
     assert scope('replace',t+Q(1,2),1-back)=='defer'
    assert scope('read',first)==back
    assert mark('stage',first,0,primary,0,[FRAME])
    first_ready=send(bus,stamp(first),'J',primary,FRAME)
    assert first_ready==FRAME
    op(first_ready)
    first_fs=root/'old-ledger'
    take=st.enter_context(a.relay.ledger(first_fs,primary))
    assert take('J',None) is None
    prepared=mark('inspect',first)
    mark('cut-loss',first)
    assert mark('inspect',first)==prepared and mark('identity',first)==install
    geometry=scope('read',t+Q(5,4))
    assert geometry==(1-back if changed else back)
    assert old.retained(first_fs/'receipt.sqlite')=='absent' and view()=='ready'
    assert mark('reconcile',t+Q(3,2),'absent',False) is None
    if scenario.startswith('observed-'):
     if land:put(take)
     else:close()
     resolve=mark('reconcile',t+Q(9,4),old.retained(first_fs/'receipt.sqlite'),view()=='retired')
     assert resolve==(['landed',1] if land else ['absent',0])
    read=a.maps.read(a.maps.SITE,a.maps.support[scope('read',newcut)])
    to=pick(read,('A','Surface2'),how)
    assert to==(secondary if changed else primary)
    offer='backup' if to==secondary else 'initial'
    grant=mark('offer',newcut,'companion',offer,FRAME)
    entitled=(changed and (carved or not uncertain) and method!='serial') or scenario=='observed-present'
    if method=='instant':
     assert scenario=='ambiguous-absent'
     entitled=True
    assert bool(grant)==entitled
    if grant:
     assert grant==('separate-custody' if carved else 'fallback')
     existing=st.enter_context(a.relay.ledger(root/grant,to))
     packet=send(bus,stamp(newcut),'J',to,FRAME)
     assert packet==FRAME and existing('J',packet)==FRAME
     assert old.retained(root/grant/'receipt.sqlite')==FRAME
     assert mark('fellow-ack',newcut,'companion',grant,FRAME)
    if not scenario.startswith('observed-'):
     if land:put(take)
     else:close()
     resolve=mark('reconcile',retire,old.retained(first_fs/'receipt.sqlite'),view()=='retired')
    assert resolve==(['landed',1] if land else ['absent',0])
    proof='31' if land else '30'
    assert send(bus,stamp(t+Q(23,8)),primary,'P',proof)==proof
    assert send(bus,stamp(t+Q(47,16)),'P','J',proof)==proof
    use=primary
    if land:
     ship=old.retained(first_fs/'receipt.sqlite')
    else:
     # No new status advances the generation unless this actual fallback
     # slot is still available under both earlier and companion duties.
     rb=t+Q(7,2)
     assert scope('read',rb)==1-back
     use=secondary
     assert mark('rotate',rb,0,0)==[1,0]
     new=mark('stage',rb,1,use,0,[FRAME])
     if method=='instant':
      assert new is False # actual companion already owns this slot
     else:
      assert new
      second=st.enter_context(a.relay.ledger(root/'fallback',use))
      f=send(bus,stamp(rb),'J',use,FRAME)
      ship=second('J',f)
      assert ship==FRAME and mark('ack',rb,1,use,0,[FRAME])==['landed',1]
    if ship is not None:
     slot=alloc((stamp(t+Q(17,4)),stamp(t+Q(35,8))),())
     assert slot and Q(slot)<=31
     assert surface(use,send(bus,slot,use,'B',ship))==FRAME
     reported=Q(slot)
    trace=mark('audit',t+Q(9,2));other=mark('fellow-audit',t+Q(9,2))
    log.append(dict(code=install[2],intent=prepared,first=primary,to=to,
         residual=survivors,companion=grant,old_journal=trace,companion_journal=other,
         counted_old=int(reported is not None),first_old=old.retained(first_fs/'receipt.sqlite'),scope=scope('audit')))
   nw,_,_=a.maps.realized_move('return',geometry,True,None,how,return_limit)
   if nw is not None:assert send(bus,34+nw,'J','Side','59')=='59'
   bad=any(a.maps.w.edge(x,y) not in a.maps.support[geometry][1] for x,y in zip(walk,walk[1:]))
   result=(n,t,False,primary,ship is not None,reported,nw,bad)
   end.append(result)
   return result
  return run
 return prepare

def settlement_result(accept,payload,role):
 return accept(role,payload)

def main():
 card,case=map(lambda p:old.assessor.read(Path(p).resolve()),sys.argv[2:4])
 mode=sys.argv[4];rows=[]
 with TemporaryDirectory() as d:
  for key,var in [('map','CIVIL_MAP_SUPPORT_CARD'),('relays','CIVIL_RELAY_CARD')]:
   p=Path(d)/(key+'.json');p.write_text(json.dumps(card[key],sort_keys=True));os.environ[var]=str(p)
  import attribution as a
  cfg=old.assessor.vector(case)
  old.assessor.public_preflight(cfg[1])
  for arm in ('joined','published'):
   for method in ('scoped','literal','serial',*(['instant'] if mode=='ambiguous-absent' else [])):
    log=[]
    a.tail=tail(a,mode,method,log)
    rows.append(dict(method=method,**old.assessor.run_arm(arm,cfg),**log[0]))
 print(json.dumps(dict(case=Path(sys.argv[3]).name,mode=mode,runs=rows),sort_keys=True))
if __name__=='__main__':main()
