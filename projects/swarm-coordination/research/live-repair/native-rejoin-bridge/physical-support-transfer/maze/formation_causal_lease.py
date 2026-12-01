"""Transfer the unchanged causal-cut index to two actual formation owners."""
from contextlib import ExitStack
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import formation_interval_hold as i
from formation_sample_authority import role, SLOT, DEADLINE
from incremental import Event, Index, whole

F=i.f
BASE={'custody':'unsettled','support':'approach'}
OWNED={'host':'custody','spare':'support'}
HEAD={'host':1,'spare':2}
A=Event('host',1,'custody','unsettled','sample:02',())
B=Event('spare',1,'support','approach','docked',( ))
PROOF={'520230':i.SHORT,'520231':i.LONG}
OLD_ASK='4102'

def end_at(depart):
    return Q(8)+depart-i.HANDOFF+F.BYTE_DELAY

def through(end, depart, fault):
    """Independent continuous projection of the immutable source hold."""
    elapsed=depart-i.HANDOFF
    events={Q(0),i.HANDOFF,depart,Q(8)+elapsed,fault,end}
    for u in F.cuts(F.START,F.GOAL,F.HIDDEN,(*F.ANCHORS,F.OLD,F.SPARE)):
        d=8*u;events.add(d if d<i.HANDOFF else d+elapsed)
    q=sorted(t for t in events if 0<=t<=Q(8)+elapsed)
    for t in set(q)|{(x+y)/2 for x,y in zip(q,q[1:])}:
        p=F.pos(t if t<=i.HANDOFF else i.HANDOFF if t<=depart else t-elapsed)
        if F.observed(p,F.HIDDEN):continue
        if t<fault and F.qualified(F.OLD,p):continue
        if depart<=t<end and F.qualified(F.SPARE,p):continue
        return False
    return True

def exercise(mode,term,due,notice,arrive,cutoff,crash,cap,proof_style):
    with TemporaryDirectory() as tmp,ExitStack() as stack:
        p=Path(tmp)
        H=stack.enter_context(role(p/'host','host'))
        S=stack.enter_context(role(p/'spare','spare'))
        J=stack.enter_context(role(p/'surveyor','surveyor'))
        wire=F.Radio(cap);stack.callback(wire.close)
        def send(t,u,v,h,drop=False):
            if h is None:return None
            m=wire.send(str(float(t)),u,v,bytes.fromhex(h),drop)[2]
            return m.hex() if m is not None else None
        sample=send(Q(1,2),'Surface2','B','4402')
        confirmation=H('sample','Surface2',sample)
        assert S('depart',str(SLOT),'B',send(SLOT,'B','Surface2',confirmation))
        assert send(Q(3,4),'Side','A','5a')=='5a'
        dock=S('dock',str(SLOT+1))
        assert dock=='5202'
        # A source-generated dock receipt does not establish either the
        # long hold or the host's original result at this receiver.
        delivered_dock=send(Q(27,16),'Surface2','P',dock) if proof_style=='split' else None
        grant=S('lease',str(i.READY),str(term),str(due))
        # The adapter declares the live dependency on an exact host sample
        # generation. The host's own response is transported independently.
        hcut={'before':Q(29,16),'at':i.READY-Q(1,128),'after':i.READY+Q(1,64),
              'too-late':i.READY+Q(1,32),'lost':i.READY+Q(1,128),
              'stale':i.READY+Q(1,128)}[arrive]
        actions=[(i.READY,'lease'),(hcut,'parent')]
        records=[B] if delivered_dock=='5202' else []
        obs=Index(BASE,OWNED)
        if records:obs.add(B)
        selected=None;retained=None
        for t,kind in sorted(actions):
            if kind=='parent':
                packet=H('replay-sample')
                received=send(t,'B','P','4101' if arrive=='stale' else packet,arrive=='lost')
                event=A if received==OLD_ASK else None
            else:
                packet=send(t,'Surface2','P','5201'+grant[4:] if notice=='stale' and grant else grant,
                            notice=='lost')
                retained=packet if packet in PROOF else None
                if retained and proof_style=='implied':
                    # The exact qualified producer can issue this token only
                    # after durable docking; the source law, not the codeword
                    # length, certifies this same-generation predecessor.
                    obs.add(B)
                    records.append(B)
                event=Event('spare',2,'support','docked',retained,(B.id,A.id)) if retained else None
            if event:
                obs.add(event)
                records.append(event)
            state,closed,_=whole(records,BASE)
            assert (obs.forward,set(obs.records)-set(obs.missing))==(state,closed)
            if selected is not None:continue
            if mode=='indexed':
                clean=obs.closed(HEAD,OWNED)
                hold=PROOF.get(obs.forward['support']) if clean else None
                allowed=hold is not None and hold>F.blackouts(F.HIDDEN)[0][1]+t-i.HANDOFF
            else:
                clean=A.id in closed and ('spare',2) in closed
                hold=PROOF.get(state['support']) if clean else None
                allowed=hold is not None and through(hold,t,i.PHYSICAL)
            if allowed and end_at(t)<=cutoff:
                assert J('lease',str(t),'Surface2',retained)==str(hold)
                assert through(hold,t,crash)
                selected=t
        side_cut=i.SHORT
        side=S('side',str(side_cut),str(due))
        if not side:
            side_cut=i.LONG
            side=S('side',str(side_cut),str(due))
        assert send(side_cut+i.SIDE,'Surface2','A',side)=='5302'
        assert side_cut+i.SIDE<=due
        if selected is not None:
            assert H('survey','P',send(end_at(selected),'P','B','4d02'))
        else:
            assert all(F.visibility(F.START,F.pos(i.HANDOFF),F.HIDDEN))
        host=H('audit'); spare=S('audit'); local=J('audit')
        assert ('sample','4402') in map(tuple,host[0])
        assert ('survey','4d02') in map(tuple,host[0]) if selected is not None else not any(x[0]=='survey' for x in host[0])
        return selected,host,spare,local,wire.tape

def main():
    F.plant_geometry()
    n=good=late=saved=0
    for args in product((i.SHORT,i.LONG),(Q(49,16),Q(25,8)),('current','stale','lost'),
              ('before','at','after','too-late','stale','lost'),
              (end_at(i.READY),DEADLINE),(i.PHYSICAL,Q(2)),(5,7)):
        for style in ('split','implied'):
            x=exercise('indexed',*args,style); y=exercise('direct',*args,style)
            assert x==y,(args,style)
            term,due,notice,arrival,cutoff,_,cap=args
            possible=(term==i.LONG and due==Q(25,8) and notice=='current' and
                        (arrival in ('before','at') or arrival=='after' and cutoff==DEADLINE)
                        and (cap>=7 or style=='implied'))
            assert (x[0] is not None)==possible,(args,style,x[0],possible)
            n+=1;good+=possible;late+=possible and arrival=='after'
            saved+=possible and cap==5
    print('paired',n,'finished',good,'late qualified parent',late,'five-byte implied predecessor',saved)
    print('unchanged indexed causal cut and whole reconstruction agree on durable and native traces')
    print('an actual lease arriving first is retained; exact parent, through-use and deadline all still matter')
    print('both independently owned older measurements and the unaffiliated report remain intact')
if __name__=='__main__':main()
