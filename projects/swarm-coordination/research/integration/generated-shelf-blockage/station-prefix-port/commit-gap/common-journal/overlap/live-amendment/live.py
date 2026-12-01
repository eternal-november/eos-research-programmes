"""A real companion receipt predates an independently requested change in old scope."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import ExitStack
from fractions import Fraction as Q
import json,sys,os
import native_helpers as old
from scope_source import plant
F=old.FRAME
CASES=('occupied','carved','provision','lost-provision','late-provision','shared-receiver','permit-lost','restart')
def scenario(a,mode,variant,meta):
 carved=mode in ('carved','permit-lost')
 auxiliary=mode in ('provision','lost-provision','late-provision','shared-receiver','restart')
 good=(mode in ('carved','provision','permit-lost','restart') or variant=='unchecked')
 def route(root,case,how,pick,alloc,end):
  _,broken,there,back,outage,relay,stale,span=case
  assert broken and relay and not stale
  def run(bus,prior,opened,_):
   send=a.maps.wire;stamp=lambda x:str(float(Q(x)))
   assert prior('read')==(0,1,3,4) and opened
   assert send(bus,'14.25','B','Far','58')=='58'
   n,_,walk=a.maps.realized_move('out',there,True,None,how,7)
   assert n is not None
   t=Q(21+n);first=t+Q(9,8);new=t+Q(19,8)
   request=t+Q(41,16);decision=t+Q(43,16);land=t+Q(11,4)
   aux_use=t+Q(29,8)
   assert t>=outage
   payload=reported=None
   with ExitStack() as st:
    B=st.enter_context(a.relay.ledger(root/'B','B'))
    scope=st.enter_context(plant(root/'panel',back,t+Q(7,4)))
    assert B('J',send(bus,stamp(t),'J','B',F,True)) is None
    geometry=scope('read',t)
    sensed=a.maps.read(a.maps.SITE,a.maps.support[geometry])
    primary=pick(sensed,('A','Surface2'),how);assert primary
    backup,=set(('A','Surface2'))-{primary}
    effect=dict(role='cave-recovery-with-amendment',arity=2,done=1,clock='rational',
       steps=[[0,1,[F],['absent',True],[F,{'field':'ignored'}]]],
       fellow=dict(job='companion',body=F,offers={'companion':'carved' if carved else 'fallback'},
                    active=['old'],fallback='fallback',outcomes=['landed'],residual=[[[]]]),
       amendment=dict(source='C',wire='76',permit='66',options=['fallback','auxiliary'],aux_use=str(aux_use)))
    old.BOOK=json.dumps(effect,sort_keys=True)
    actor=st.enter_context(old.writer(root/'writer',variant))
    put,take,close,view=st.enter_context(old.mailbox(root/'inbox'))
    original=st.enter_context(a.relay.ledger(root/'old',primary))
    assert original('J',None) is None
    assert send(bus,stamp(t+Q(1,16)),'P',primary,'62')=='62'
    assert send(bus,stamp(t+Q(1,4)),'P',backup,'62')=='62'
    assert scope('lease',t,first)==[back,str(first)]
    assert scope('replace',t+Q(1,2),1-back)=='defer'
    assert scope('read',first)==back and actor('stage',first,0,primary,0,[F])
    put(send(bus,stamp(first),'J',primary,F))
    prepared=actor('inspect',first)
    actor('cut-loss',first)
    assert actor('inspect',first)==prepared
    now=scope('read',t+Q(5,4))
    assert now!=back and actor('reconcile',t+Q(3,2),'absent',False) is None
    live=pick(a.maps.read(a.maps.SITE,a.maps.support[scope('read',new)]),('A','Surface2'),how)
    assert live==backup
    footprint=actor('offer',new,'companion','companion',F)
    assert footprint==('carved' if carved else 'fallback')
    companion=st.enter_context(a.relay.ledger(root/footprint,backup))
    assert companion('J',send(bus,stamp(new),'J',backup,F))==F
    assert actor('fellow-ack',new,'companion',footprint,F)
    # The source control proposal and optional backup reservation are
    # separate real radio deliveries. The original six-byte transfer
    # cannot use the reservation until the receive debit has aged out.
    candidate='auxiliary' if auxiliary else 'fallback'
    observed_grant=None
    gtime=t+(Q(21,8) if mode=='late-provision' else Q(5,2))
    # Private is an independent receiver account at the already
    # reached alternate contact. Without it the grant shares the
    # companion's charged receive window and cannot itself arrive.
    provision_endpoint=backup if mode=='shared-receiver' else 'Private'
    def qualified_aux(at):
     msg=send(bus,stamp(at),'C',provision_endpoint,'65',mode=='lost-provision')
     return str(at) if msg=='65' else None
    if auxiliary and gtime<request:observed_grant=qualified_aux(gtime)
    proposal=send(bus,stamp(request),'C','P','76')
    assert proposal=='76'
    if auxiliary and gtime>request:observed_grant=qualified_aux(gtime)
    unchanged=actor('inspect',decision);ledger=actor('fellow-audit',decision)
    args=(0,'C',proposal,candidate,observed_grant)
    if mode=='restart':
     assert actor('amend-and-exit',decision,*args) is None
     amendment=actor('revision',decision)
    else:
     amendment=actor('amend',decision,*args)
    assert (amendment is not None)==good
    assert actor('inspect',decision)==unchanged and actor('fellow-audit',decision)==ledger
    version=actor('revision',decision)
    assert version==([1,candidate,['absent','landed'],'66'] if good else [0,'fallback',['landed'],None])
    if good:
     right=send(bus,stamp(t+Q(87,32)),'P',primary,amendment[3],mode=='permit-lost')
    else:right=None
    if right=='66':
     close()
     expected=['absent',0]
    else:
     take(original);expected=['landed',1]
    actual=old.retained(root/'old'/'receipt.sqlite')
    settled=actor('reconcile',land,actual,view()=='retired')
    assert settled==expected
    code='30' if right else '31'
    assert send(bus,stamp(t+Q(23,8)),primary,'P',code)==code
    assert send(bus,stamp(t+Q(47,16)),'P','J',code)==code
    relay=radio_relay=primary
    if right:
     rb=aux_use if candidate=='auxiliary' else t+Q(7,2)
     here=a.maps.read(a.maps.SITE,a.maps.support[scope('read',rb)])
     relay=pick(here,('A','Surface2'),how);assert relay==backup
     radio_relay=provision_endpoint if candidate=='auxiliary' else relay
     assert actor('rotate',rb,0,0)==[1,0]
     go=actor('stage',rb,1,relay,0,[F])
     if variant=='unchecked':
      assert not go
     else:
      assert go
      successor=st.enter_context(a.relay.ledger(root/candidate,backup))
      payload=successor('J',send(bus,stamp(rb),'J',radio_relay,F))
      assert payload==F and actor('ack',rb,1,backup,0,[F])==['landed',1]
    else:
     payload=actual
    if payload==F:
     slot=alloc((stamp(t+Q(17,4)),stamp(t+Q(35,8))),())
     assert slot and Q(slot)<=31
     assert B(relay,send(bus,slot,radio_relay,'B',payload))==F
     reported=Q(slot)
    meta.append(dict(epoch=version,provision=observed_grant,request_cut=str(request),amendment_cut=str(decision),
      companion=ledger,footprint=footprint,permit=right,original=actual,recovery=settled,
      prepared=prepared,surface=relay,physical_forward=radio_relay,old_trace=actor('audit',t+Q(9,2))))
   nw,_,_=a.maps.realized_move('return',now,True,None,how,span)
   if nw is not None:assert send(bus,34+nw,'J','Side','59')=='59'
   invalid=any(a.maps.w.edge(x,y) not in a.maps.support[now][1] for x,y in zip(walk,walk[1:]))
   data=(n,t,False,primary,reported is not None,reported,nw,invalid)
   end.append(data);return data
  return run
 return route

def main():
 card,case=map(lambda p:old.assessor.read(Path(p).resolve()),sys.argv[2:4])
 name=sys.argv[4]
 assert name in CASES
 with TemporaryDirectory() as d:
  for key,env in [('map','CIVIL_MAP_SUPPORT_CARD'),('relays','CIVIL_RELAY_CARD')]:
   p=Path(d)/(key+'.json');p.write_text(json.dumps(card[key],sort_keys=True));os.environ[env]=str(p)
  import attribution as a
  v=old.assessor.vector(case)
  old.assessor.public_preflight(v[1])
  rows=[]
  for arm in ('joined','published'):
   for variant in ('scoped','literal',*(['unchecked'] if name=='occupied' else [])):
    z=[];a.tail=scenario(a,name,variant,z)
    r=old.assessor.run_arm(arm,v)
    assert len(z)==1
    rows.append(dict(variant=variant,**z[0],**r))
 print(json.dumps(dict(case=Path(sys.argv[3]).name,mode=name,runs=rows),sort_keys=True))
if __name__=='__main__':main()
