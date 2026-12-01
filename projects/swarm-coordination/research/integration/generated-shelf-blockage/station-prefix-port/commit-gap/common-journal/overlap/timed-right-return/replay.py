"""Native report remains live through a second durable closure-right transfer."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import ExitStack,contextmanager
from subprocess import Popen,PIPE
from fractions import Fraction as Q
import json,sys,os
import native_helpers as old
from scope_source import plant
from policy import select
from window import advise
MODES=('split','no-fence','custody-release','deferred','inband','loss-ack','lost-return')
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
def scenario(a,mode,variant,meta):
 guard=mode if mode in ('no-fence','custody-release','inband') else variant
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
    data_port=backup
    control_port='Far'
    trans=t+Q(81,32)
    td=t+Q(21,8)
    hold=t+Q(35,8)
    forward=t+Q(15,4)
    options=lambda role: (role,guard,1,td,hold,forward)
    def at(v):return str(v)
    with child(root/'ownerA','return_owner',options('A')) as A:
     ticket=A('send-right',at(trans),1,'Private')
    msg=send(bus,stamp(trans),data_port,'Private',ticket[-1])
    assert msg=='83'
    def ownB(*args):
     with child(root/'ownerB','return_owner',options('B')) as b:
      return b(*args)
    assert ownB('install',at(trans),ticket[:-1]+[msg])
    proposal=send(bus,stamp(request),'C','P','76')
    assert proposal=='76'
    cert_at=t+Q(171,64)
    with child(root/'ownerA','return_owner',options('A')) as A:
     cert=A('hold-proof',at(cert_at))
    assert cert==[1,'A',str(hold),'85']
    assert send(bus,stamp(cert_at),data_port,'P',cert[-1])=='85'
    observed_grant=str(gtime)
    unchanged=actor('inspect',decision);ledger=actor('fellow-audit',decision)
    args=(0,'C',proposal,candidate,observed_grant)
    assert actor('amend-and-exit',decision,*args) is None
    amendment=actor('revision',decision)
    assert actor('inspect',decision)==unchanged and actor('fellow-audit',decision)==ledger
    version=actor('revision',decision)
    assert version==amendment==[1,candidate,['absent','landed'],'66']
    proof_cut=t+Q(47,16)
    choice_cue=t+3
    selection=t+Q(49,16)
    right=send(bus,stamp(t+Q(87,32)),'P',primary,amendment[3])
    assert right=='66'
    close()
    assert old.retained(root/'old'/'receipt.sqlite')=='absent'
    assert actor('reconcile',land,'absent',view()=='retired')==['absent',0]
    assert send(bus,stamp(t+Q(23,8)),primary,'P','30')=='30'
    old_cue=send(bus,stamp(proof_cut),'P','J','30')
    cue=send(bus,stamp(choice_cue),'P','J','85')
    assert (old_cue,cue)==('30','85')
    local=[old_cue,['P',1,str(choice_cue),str(hold),cue]]
    cfg=[str(selection),str(aux_use)]
    with child(root/'controller','dispatch',cfg) as ctl:
     assert ctl('stage','move',variant) is None
     assert ctl('observe',local)
    with child(root/'controller','dispatch',cfg) as ctl:
     dest,local_read=ctl('resume')
    assert dest==select('move',('30','A'),'literal')=='A' and local_read==local

    def transfer(A,when,port,erased=False):
     ticket=ownB('send-right',at(when),2,port)
     assert ticket==[1,2,'B','A','84']
     observed=send(bus,stamp(when),'Private',port,ticket[-1],erased)
     if observed:
      assert A('install',at(when),ticket[:-1]+[observed])
      assert A('install',at(when),ticket[:-1]+[observed])
     return observed
    rel=t+Q(7,2) # companion intake charge has aged out, but old ingress lies within 1
    # The separate source delivers a footprint instruction to the
    # return-right holder. In-band use must preserve earlier future
    # ingress, not just currently free broker bytes.
    read_cut=t+Q(25,8)
    tagged=send(bus,stamp(read_cut),'P','Private','88')
    foot=[[data_port,at(aux_use),6],[control_port,at(t+Q(31,8)),1]]
    opts=[[data_port,at(rel)]]
    if mode not in ('deferred','inband'):opts.append([control_port,at(rel)])
    opts.append([data_port,at(t+Q(19,4))])
    actual_plan=ownB('book-return',at(read_cut),[1,'P',tagged] if tagged else None,foot,opts)
    assert actual_plan==advise(foot,opts,'literal')
    if mode=='inband':grant_path=data_port
    elif Q(actual_plan[1])==rel:grant_path=actual_plan[0]
    else:
     assert actual_plan==[data_port,at(t+Q(19,4))] and mode=='deferred'
     grant_path=None
    if mode!='inband':
     assert ownB('send-right',at(rel),2,data_port) is None
     assert ownB('read',at(rel))[:2]==['held',1]
    with child(root/'ownerA','return_owner',options('A')) as A:
     back_right=transfer(A,rel,grant_path,mode=='lost-return') if grant_path else None
     early=t+Q(57,16)
     first_close=A('close',at(early))
     assert first_close==(mode=='no-fence')
    # Reopen actual local state after new authority has potentially
    # installed but before old effect; the use certificate must survive.
    A=st.enter_context(child(root/'ownerA','return_owner',options('A')))
    assert actor('rotate',aux_use,0,0)==[1,0]
    assert actor('stage',aux_use,1,backup,0,[F])
    wire=send(bus,stamp(aux_use),'J',data_port,F)
    inbound=bus.tape[-1][1]
    assert inbound[:2]==(1,int(mode!='inband'))
    accepted=A('in',at(aux_use),wire)
    assert (accepted==F)==(mode not in ('inband','no-fence'))
    if accepted:assert actor('ack',aux_use,1,backup,0,[F])==['landed',1]
    after_local=t+Q(59,16)
    misleading_close=A('close',at(after_local))
    assert misleading_close==(mode=='custody-release')

    payload=A('out',at(forward))
    assert (payload==F)==(mode not in ('inband','no-fence','custody-release'))
    done=False
    if payload:
     slot=alloc((stamp(forward),stamp(t+Q(35,8))),())
     assert Q(slot)==forward<=31
     assert B(backup,send(bus,slot,data_port,'B',payload))==F
     reported=Q(slot)
     return_ack=t+Q(31,8)
     notice=send(bus,stamp(return_ack),'B',control_port,'87',mode=='loss-ack')
     done=A('complete',at(return_ack),['B',1,notice] if notice else None)
     assert done==(mode!='loss-ack')
    else:notice=None
    late=t+4
    if first_close:close_cut=early
    elif misleading_close:close_cut=after_local
    elif A('close',at(late)):close_cut=late
    elif mode=='deferred':
     later=t+Q(19,4)
     assert transfer(A,later,data_port)=='84'
     assert A('close',at(later))
     close_cut=later
    elif mode=='lost-return':
     assert A('read',at(late))[:2]==['outbox',1]
     assert ownB('read',at(late))[:2]==['outbox',2]
     close_cut=None
    elif mode in ('loss-ack','inband'):
     later=t+Q(71,16)
     assert later>hold and A('close',at(later))
     close_cut=later
    else:raise AssertionError('expected closure did not happen')
    history=A('snapshot',at(t+5))
    assert (history==F)==(accepted==F)
    meta.append(dict(mode=mode,through=str(choice_cue),
         local_stored=history,old_delivery=str(reported) if reported is not None else None,
         close_cut=str(close_cut) if close_cut is not None else None,read_end=A('read',at(t+5)),
         return_right=back_right,scheduled=actual_plan,old_ack=notice,done=done,prior=ledger,
         inbound=list(inbound[:2]),older_open_at_close_cut=not(first_close or misleading_close)))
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
    z=[];a.tail=scenario(a,name,variant,z)
    r=old.assessor.run_arm(arm,v)
    assert len(z)==1
    rows.append(dict(variant=variant,**z[0],**r))
 print(json.dumps(dict(case=Path(sys.argv[3]).name,mode=name,runs=rows),sort_keys=True))
if __name__=='__main__':main()
