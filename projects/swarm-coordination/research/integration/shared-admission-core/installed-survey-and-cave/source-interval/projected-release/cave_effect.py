"""Exact material footprints for a native contact; installed receipt gate unchanged."""
from fractions import Fraction as Q
from projection import source
LOG=[]
def factory(a,mode):
 def tail(root,case,motion_kind,pick,allocate,expected):
  _,broken,there,back,outage,relay_open,stale,return_limit=case
  assert broken and relay_open and not stale and outage is not None
  def task(r,shared,opened,_):
   assert opened and shared('read')==(0,1,3,4)
   wire=a.maps.wire
   assert wire(r,'14.25','B','Far','58')=='58'
   n,ray,walk=a.maps.realized_move('out',there,True,None,motion_kind,7)
   assert n is not None
   t=Q(21+n)
   assert t>=outage
   stamp=lambda t:str(float(t))
   W=a.maps.w
   before=a.maps.support[back]
   opposite=a.maps.support[1-back]
   # Qualified capture at the actual site feeds both the same ordinary
   # published and installed candidate selectors.
   local=a.maps.read(a.maps.SITE,before)
   chosen=pick(local,('A','Surface2'),motion_kind)
   assert chosen and a.strong.visible(before,chosen)
   changed_edge=W.edge((0,0),(0,1))
   assert changed_edge in before[1]
   scene=before[0]+(W.panel(changed_edge),)
   positive=(scene,{W.edge(x,y) for x,ys in W.graph(scene).items() for y in ys})
   assert changed_edge not in positive[1] and not W.block(a.maps.SITE,a.maps.SITE,scene,W.R)
   assert a.strong.visible(positive,chosen)
   assert positive[1]!=before[1] and not a.strong.visible(opposite,chosen)
   phases={'seen':before,'next':opposite if mode=='adverse' else positive,'alternative':opposite}
   caps={k:[r for r in ('A','Surface2') if a.strong.visible(S,r)] for k,S in phases.items()}
   book=t+Q(1,2);deadline=t+Q(3,4);use=t+Q(9,8)
   requests={'next':str(deadline)}
   if mode=='latent':requests['alternative']=str(deadline)
   hold=settled=selected=None
   with a.relay.ledger(root/'surface','B') as sink, source(root/'projection-source',
                                dict(initial='seen',book=str(book),requests=requests,phases=caps)) as P:
    assert sink('J',wire(r,stamp(t),'J','B',a.relay.FRAME,True)) is None
    placement=('blanket' if mode=='blanket' else
               'direct' if motion_kind!='checked' else 'checked')
    accepted=P('admit',t,placement,[(chosen,str(use))])
    assert accepted==(mode=='compatible')
    if accepted:
     selected=chosen
     grant=wire(r,stamp(t+Q(1,16)),'P',selected,'62')
     assert grant=='62'
    assert Q(P('request',book,'next'))==book
    if accepted:
     actual=P('effect',use,chosen)
     assert actual=='next' and a.strong.visible(phases[actual],selected)
     with a.relay.ledger(root/'relay',selected) as take:
      hold=take('J',wire(r,stamp(use),'J',selected,a.relay.FRAME))
     if hold:
      slot=allocate((stamp(t+Q(17,8)),stamp(t+Q(9,4))),())
      assert slot and Q(slot)<=31
      assert sink(selected,wire(r,slot,selected,'B',hold))==a.relay.FRAME
      settled=Q(slot)
    assert P('read',t+Q(5,4))=='next'
    LOG.append(dict(events=P('audit',t+Q(5,4)),edge=changed_edge,footprint=chosen))
   # An actually changed scene is swept, not only its map ID. The ordinary
   # return actor still uses the present site reading, separately from custody.
   assert a.maps.read(a.maps.SITE,phases["next"])==a.maps.read(a.maps.SITE,a.maps.support[1-back if mode=="adverse" else back])
   final=1-back if mode=='adverse' else back
   nw,_,path=a.maps.realized_move('return',final,True,None,motion_kind,return_limit)
   if nw is not None:
    assert all(not W.block(x,y,phases['next'][0],W.R) for x,y in zip(path,path[1:]))
    assert wire(r,34+nw,'J','Side','59')=='59'
   invalid=any(W.edge(x,y) not in phases['next'][1] for x,y in zip(walk,walk[1:]))
   result=(n,t,False,selected,bool(hold),settled,nw,invalid)
   assert bool(settled)==(mode=='compatible')
   expected.append(result)
   return result
  return task
 return tail
