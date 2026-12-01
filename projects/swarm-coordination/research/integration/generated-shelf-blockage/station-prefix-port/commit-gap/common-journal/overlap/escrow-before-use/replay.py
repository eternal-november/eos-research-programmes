"""A live fallback can be physically preserved but not identifiable at dispatch."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import ExitStack,contextmanager
from subprocess import Popen,PIPE
from fractions import Fraction as Q
import json,sys,os
import native_helpers as old
from scope_source import plant
from policy import select,choose_offer,MODES
F=old.FRAME
BODY='77070c0102'
@contextmanager
def child(root,name,args):
 root.mkdir(exist_ok=True)
 cmd=[sys.executable,'-I',str(Path(__file__).with_name(name+'.py')),*map(str,args)]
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
def scenario(a,mode,variant,activate,lost,meta):
 closure='unconstrained' if mode=='both' else ('fixed' if mode=='fixed' else 'transferable')
 if mode in ('fixed','both'):assert not activate and not lost
 assert not lost or activate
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
    # A second physically visible candidate in each geometry, whose
    # own intake window and closure rights are independent of the native relay.
    site=a.maps.SITE
    extra,third={(1,3):((1,4),(1,5)),(1,4):((1,3),(1,2))}[site]
    m=a.maps.support[now]
    from live_relay_actor import ports as positions
    assert len({extra,third,positions[backup]})==3
    for pos in (extra,third,positions[backup]):
     assert not a.maps.w.block(pos,pos,m[0],a.maps.w.R)
     assert a.maps.w.ray(site,a.maps.w.xy(pos),m[0])[1] is None
    endpoints={'A':backup,'B':'Private','R':'Side'}
    trans=t+Q(41,16)-Q(1,32)
    td=t+Q(21,8)
    oc=t+Q(169,64)
    end_hold=t+Q(35,8)
    # The two owners take transactions in separate durable processes.
    arg=lambda name:[name,closure,1,td,oc,end_hold]
    with child(root/'ownerA','owner',arg('A')) as o:
     ticket=o('give',str(trans)) if activate else None
     if activate:assert ticket==[1,1,'A','B','83']
    alt=send(bus,stamp(trans),backup,'Private',ticket[-1],lost) if ticket else None
    assert (alt is not None)==(activate and not lost)
    with child(root/'ownerB','owner',arg('B')) as o:
     if alt:
      x=ticket[:-1]+[alt]
      assert o('install',str(trans),x) and o('install',str(trans),x)
    owner={role:st.enter_context(child(root/('owner'+role),'owner',arg(role))) for role in ('A','B')}
    observed_grant=str(gtime)
    proposal=send(bus,stamp(request),'C','P','76')
    assert proposal=='76'
    changed={k:port('close',str(oc)) for k,port in owner.items()}
    available={k for k,v in changed.items() if not v}
    expected_open=(set() if mode=='both' else {'A','B'} if lost else {'A'} if activate else {'B'})
    assert available==expected_open
    proofs={}
    for j,(k,port) in enumerate(owner.items()):
     observed=t+Q(171+j,64)
     cert=port('fence',str(observed))
     if cert:
      assert cert==[1,k,str(end_hold),'85' if k=='A' else '86']
      wire=send(bus,stamp(observed),endpoints[k],'P',cert[-1])
      assert wire==cert[-1]
      proofs[k]=wire
    assert set(proofs)==available
    unchanged=actor('inspect',decision);ledger=actor('fellow-audit',decision)
    args=(0,'C',proposal,candidate,observed_grant)
    assert actor('amend-and-exit',decision,*args) is None
    amendment=actor('revision',decision)
    assert actor('inspect',decision)==unchanged and actor('fellow-audit',decision)==ledger
    version=actor('revision',decision)
    assert version==amendment==[1,candidate,['absent','landed'],'66']
    # Optional data spends the courier's receive budget in the
    # interference arm, but not the old writer's or payload receiver's.
    selection=t+Q(49,16)
    offer_cut=t+Q(175,64)
    proof_cut=t+Q(47,16)
    choice_cue=t+3
    with child(root/'controller','dispatch',[str(selection),str(aux_use)]) as ctl:
     admitted=ctl('stage',mode,variant)
    assert admitted==choose_offer(mode,'literal')
    right=send(bus,stamp(t+Q(87,32)),'P',primary,amendment[3])
    assert right=='66'
    if admitted:
     assert send(bus,stamp(offer_cut),'Far',admitted,BODY)==BODY
    close()
    actual=old.retained(root/'old'/'receipt.sqlite')
    retired=actor('reconcile',land,actual,view()=='retired')
    assert retired==['absent',0]
    assert send(bus,stamp(t+Q(23,8)),primary,'P','30')=='30'
    old_cue=send(bus,stamp(proof_cut),'P','J','30')
    assert old_cue=='30'
    through=next(iter(proofs),None)
    cue=None
    trace=None
    if through and mode!='fixed':
     cue=send(bus,stamp(choice_cue),'P','J',proofs[through])
     trace=bus.tape[-1][1]
     assert trace[:2]==(1,int(admitted!='J'))
     assert cue==(proofs[through] if admitted!='J' else None)
    assert choice_cue<selection<aux_use<=end_hold
    with child(root/'controller','dispatch',[str(selection),str(aux_use)]) as ctl:
     # Courier receives no owner query and sees no closed-state vector.
     local=[old_cue,['P',1,str(choice_cue),str(end_hold),cue] if cue else None]
     assert ctl('observe',local)
    with child(root/'controller','dispatch',[str(selection),str(aux_use)]) as ctl:
     dest,local_read=ctl('resume')
     assert local_read==local
     certified={'85':'A','86':'B'}.get(cue)
     assert dest==select(mode,(old_cue,certified),'literal')
    accepted_flag=None
    relay=radio_relay=primary
    if dest:
     assert dest in endpoints
     radio_relay=endpoints[dest]
     relay=backup # fixed logical custodian; physical receiver is bound separately
     assert actor('rotate',aux_use,0,0)==[1,0]
     assert actor('stage',aux_use,1,relay,0,[F])
     packet=send(bus,stamp(aux_use),'J',radio_relay,F)
     assert packet==F
     if dest=='R':
      with child(root/'protectedThird','owner',['R','fixed',1,td,oc,end_hold]) as hold:
       payload=hold('custody',str(aux_use),packet)
     else:
      payload=owner[dest]('custody',str(aux_use),packet)
      assert (payload==F)==(dest in available)
     accepted_flag=payload is not None
     if accepted_flag:assert actor('ack',aux_use,1,relay,0,[F])==['landed',1]
    assert (dest,payload==F)==(
     ('B',True) if mode=='fixed' else
     (through,True) if mode in ('move','split') else
     ('R',True) if mode=='third' else
     ('B',not activate) if mode=='force' else (None,False))
    if payload==F:
     slot=alloc((stamp(t+Q(17,4)),stamp(t+Q(35,8))),())
     assert slot and Q(slot)<=31
     assert B(relay,send(bus,slot,radio_relay,'B',payload))==F
     reported=Q(slot)
    meta.append(dict(mode=mode,activate=activate,transfer_lost=lost,
      closures=changed,kept=sorted(available),seen=cue,old=old_cue,admitted=admitted,
      dest=dest,accepted=accepted_flag,proof_charge=list(trace[:2]) if trace else None,
      prior=ledger,old_trace=actor('audit',t+Q(9,2)),
      geometrical_ports=[list(positions[backup]),list(extra),list(third)]))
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
 activate,lost=map(lambda x:bool(int(x)),sys.argv[5:7])
 assert name in MODES
 with TemporaryDirectory() as d:
  for key,env in [('map','CIVIL_MAP_SUPPORT_CARD'),('relays','CIVIL_RELAY_CARD')]:
   p=Path(d)/(key+'.json');p.write_text(json.dumps(card[key],sort_keys=True));os.environ[env]=str(p)
  import attribution as a
  v=old.assessor.vector(case)
  old.assessor.public_preflight(v[1])
  rows=[]
  for arm in ('joined','published'):
   for variant in ('scoped','literal'):
    z=[];a.tail=scenario(a,name,variant,activate,lost,z)
    r=old.assessor.run_arm(arm,v)
    assert len(z)==1
    rows.append(dict(variant=variant,**z[0],**r))
 print(json.dumps(dict(case=Path(sys.argv[3]).name,mode=name,activate=activate,transfer_lost=lost,runs=rows),sort_keys=True))
if __name__=='__main__':main()
