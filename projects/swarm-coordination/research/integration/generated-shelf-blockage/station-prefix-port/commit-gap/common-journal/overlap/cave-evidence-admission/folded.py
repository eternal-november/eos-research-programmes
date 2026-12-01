"""Place a genuine new report without suppressing the old custody proof."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import ExitStack,contextmanager
from subprocess import Popen,PIPE
from fractions import Fraction as Q
import json,sys,os
import native_helpers as old
from scope_source import plant
from continuation import select
F=old.FRAME
CASES={
 'local':(6,False,False,False,None),
 'split':(6,False,True,False,'Side'),
 'forced':(6,False,False,True,'J'),
 'headroom':(5,False,False,False,'J'),
 'carried':(5,True,False,False,None),
 'forced-carried':(5,True,False,True,'J'),
 'split-carried':(5,True,True,False,'Side'),
}
BODY='77070c010201'
@contextmanager
def courier(root,when):
 root.mkdir(exist_ok=True)
 cmd=[sys.executable,'-I',str(Path(__file__).with_name('courier.py')),str(when)]
 with Popen(cmd,text=True,stdin=PIPE,stdout=PIPE,cwd=root) as p:
  def tell(*a):
   print(json.dumps(a),file=p.stdin,flush=True)
   got=p.stdout.readline()
   assert got
   return json.loads(got)
  try:yield tell
  finally:
   p.stdin.close()
   assert p.wait(timeout=5)==0
   p.stdout.close()
def scenario(a,placement,variant,permit_lost,meta):
 size,carried,split,force,selected=CASES[placement]
 offer_body=BODY[:2*size]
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
       fellow=dict(job='companion',body=F,offers={'companion':'fallback'},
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
    assert send(bus,stamp(t+Q(3,2)),'Far','P','77')=='77'
    older_at=t+Q(35,16)
    earlier_wire=send(bus,stamp(older_at),'C','J','45') if carried else None
    assert earlier_wire==('45' if carried else None)
    live=pick(a.maps.read(a.maps.SITE,a.maps.support[scope('read',new)]),('A','Surface2'),how)
    assert live==backup
    footprint=actor('offer',new,'companion','companion',F)
    assert footprint=='fallback'
    companion=st.enter_context(a.relay.ledger(root/footprint,backup))
    assert companion('J',send(bus,stamp(new),'J',backup,F))==F
    assert actor('fellow-ack',new,'companion',footprint,F)
    # The source control proposal and optional backup reservation are
    # separate real radio deliveries. The original six-byte transfer
    # cannot use the reservation until the receive debit has aged out.
    candidate='auxiliary'
    gtime=t+Q(5,2)
    # Private is an independent receiver account at the already
    # reached alternate contact. Without it the grant shares the
    # companion's charged receive window and cannot itself arrive.
    provision_endpoint='Private'
    assert send(bus,stamp(gtime),'C',provision_endpoint,'65')=='65'
    observed_grant=str(gtime)
    proposal=send(bus,stamp(request),'C','P','76')
    assert proposal=='76'
    unchanged=actor('inspect',decision);ledger=actor('fellow-audit',decision)
    args=(0,'C',proposal,candidate,observed_grant)
    assert actor('amend-and-exit',decision,*args) is None
    amendment=actor('revision',decision)
    assert actor('inspect',decision)==unchanged and actor('fellow-audit',decision)==ledger
    version=actor('revision',decision)
    assert version==amendment==[1,candidate,['absent','landed'],'66']
    # Place a separately proposed job before knowing whether the
    # old effect can land. The role-local courier has only future
    # delivered status, never the writer's private mailbox row.
    offer_cut=t+Q(173,64)
    proof_cut=t+Q(47,16)
    options=('J','Side') if split else ('J',)
    assert earlier_wire is None or offer_cut-1<=older_at<proof_cut and proof_cut-1<=older_at
    used=len(bytes.fromhex(earlier_wire)) if earlier_wire else 0
    with courier(root/'courier',proof_cut) as ctl:
     place,debited=ctl('stage',1,options,offer_body,earlier_wire,variant,force)
     reference,strategy=select(options,'literal',used,size)
     if force:reference,strategy='J',None
     assert place==reference==selected and debited==used
     old_cue_blocked=place=='J' and size+used+1>6
     if place:
      packet=send(bus,stamp(offer_cut),'Far',place,offer_body)
      assert packet==offer_body and ctl('paid',1,packet)
    right=send(bus,stamp(t+Q(87,32)),'P',primary,amendment[3],permit_lost)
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
    received=send(bus,stamp(proof_cut),'P','J',code)
    assert received==(None if old_cue_blocked else code)
    trial_wire=bus.tape[-1][1]
    assert trial_wire[:2]==(1,int(not old_cue_blocked))
    assert trial_wire[2]==(None if old_cue_blocked else bytes.fromhex(code))
    with courier(root/'courier',proof_cut) as ctl:
     assert ctl('read',1)==[place,int(place is not None),None]
     # A report for an older occurrence would still be true, but
     # it cannot authorize this occurrence's retry.
     assert ctl('cue',1,['P',0,str(proof_cut),'30'])=='hold'
     cmd=ctl('cue',1,['P',1,str(proof_cut),received] if received else None)
     seen=ctl('read',1)[2]
    if strategy:
     typed={'30':'absent','31':'landed'}[received]
     assert cmd==strategy[typed]
    relay=radio_relay=primary
    if cmd=='retry':
     assert received=='30' and right=='66'
     rb=aux_use
     here=a.maps.read(a.maps.SITE,a.maps.support[scope('read',rb)])
     relay=pick(here,('A','Surface2'),how);assert relay==backup
     radio_relay=provision_endpoint
     assert actor('rotate',rb,0,0)==[1,0]
     assert actor('stage',rb,1,relay,0,[F])
     successor=st.enter_context(a.relay.ledger(root/candidate,backup))
     payload=successor('J',send(bus,stamp(rb),'J',radio_relay,F))
     assert payload==F and actor('ack',rb,1,backup,0,[F])==['landed',1]
    elif actual==F:
     # A native original holder can autonomously publish settled
     # work via its distinct authorized source-to-surface route.
     payload=actual
    else:
     assert force and received is None
    if payload==F:
     slot=alloc((stamp(t+Q(17,4)),stamp(t+Q(35,8))),())
     assert slot and Q(slot)<=31
     assert B(relay,send(bus,slot,radio_relay,'B',payload))==F
     reported=Q(slot)
    meta.append(dict(epoch=version,provision=observed_grant,request_cut=str(request),amendment_cut=str(decision),
      companion=ledger,footprint=footprint,permit=right,original=actual,recovery=settled,
      prepared=prepared,surface=relay,physical_forward=radio_relay,old_trace=actor('audit',t+Q(9,2)),
      place=place,seen=seen,decision=cmd,offer_cut=str(offer_cut),proof_cut=str(proof_cut),
      old_local_debit=used,offer_body=offer_body,proof_charge=list(trial_wire[:2]),proof_rx_total=trial_wire[4]))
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
 permit_lost=bool(int(sys.argv[5]))
 assert name in CASES
 with TemporaryDirectory() as d:
  for key,env in [('map','CIVIL_MAP_SUPPORT_CARD'),('relays','CIVIL_RELAY_CARD')]:
   p=Path(d)/(key+'.json');p.write_text(json.dumps(card[key],sort_keys=True));os.environ[env]=str(p)
  import attribution as a
  v=old.assessor.vector(case)
  old.assessor.public_preflight(v[1])
  rows=[]
  for arm in ('joined','published'):
   for variant in ('scoped','literal'):
    z=[];a.tail=scenario(a,name,variant,permit_lost,z)
    r=old.assessor.run_arm(arm,v)
    assert len(z)==1
    rows.append(dict(variant=variant,**z[0],**r))
 print(json.dumps(dict(case=Path(sys.argv[3]).name,mode=name,permit_lost=permit_lost,runs=rows),sort_keys=True))
if __name__=='__main__':main()
