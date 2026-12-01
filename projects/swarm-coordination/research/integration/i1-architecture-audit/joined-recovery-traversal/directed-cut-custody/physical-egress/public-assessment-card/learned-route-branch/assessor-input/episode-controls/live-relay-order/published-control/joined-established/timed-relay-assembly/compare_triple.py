"""Use native result lookup, motion and timed delivery on the same execution."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
import json,sqlite3,sys
import live_relay as relay
import run_maps
from compare_cops_live import compared_popen,NATIVE_POPEN
import relay_slot_solver as schedule
from live_relay_actor import visible

F=relay.FRAME

def stamp(t):return str(float(t))

def scenario(root,case,select,allocate):
    event,cue,permission,load,notice,grant,withdraw=case
    def phase(r,shared,opened,kind):
        assert opened and shared('read')==(0,1,3,4)
        w=relay.wire
        assert w(r,'14.25','B','Far','58')=='58'
        moves,orig,_=relay.realized_move('out',0,True,None,kind,7)
        assert moves is not None
        ta=Q(21+moves)
        assert w(r,stamp(ta),'J','B',F,True) is None
        current=int(event in ('before-relay','after-read'))
        at_read=int(event=='before-relay')
        visible_obs={'fresh':lambda:relay.read(relay.SITE,relay.support[at_read]),
                   'at-dispatch':lambda:relay.read(relay.SITE,relay.support[current]),
                   'old':lambda:orig,'absent':lambda:None}[cue]()
        roles=('A','Surface2') if permission=='either' else ('A',)
        pick=select(visible_obs,roles,kind)
        # One already scheduled earlier receive at surface base. Its cut
        # is admitted as part of the source offer, not hidden from either scheduler.
        old_time={'free':None,'busy':ta+Q(19,16),'edge':ta+Q(5,4)}[load]
        token=None
        if pick:
            tag={'both':'62','early':'65','later':'6c','local':'6d'}[grant]
            token=w(r,stamp(ta+Q(1,16)),'P',pick,tag,notice=='lost')
        taken=None;arrived=None;sent=False;dispatch=None;reason='no-contact'
        if pick:
            with relay.ledger(root/'relay',pick) as take:
                taken=take('J',w(r,stamp(ta+Q(9,8)),'J',pick,F,
                       not visible(relay.support[current],pick)))
        if old_time is not None:assert w(r,stamp(old_time),'Q','B','44')=='44'
        if taken:
            # The offered term is the one which really arrives at the
            # actor and already bound through the offered slots. This
            # rank is not inferred from the old exact custody record.
            early,later=stamp(ta+Q(17,8)),stamp(ta+Q(9,4))
            slots={'62':(early,later),'65':(early,),'6c':(later,),'6d':(),None:()}[token]
            earlier=() if old_time is None else ((stamp(old_time),1),)
            dispatch=allocate(slots,earlier)
            reason='no-admitted-slot'
            if dispatch is not None:
                assert Q(dispatch)<=31 and Q(dispatch)>ta+Q(9,8)
                # Separate effect-time source authority; received scope
                # can be invalidated after scheduling. The scheduler
                # never gets the actual later withdrawal.
                with sqlite3.connect(root/'grant.db') as c:
                    c.executescript('create table law(t text primary key); create table issued(t text primary key);')
                    valid=(early,later) if grant=='both' else (early,) if grant=='early' else (later,) if grant=='later' else ()
                    c.executemany('insert into law values (?)',[(s,) for s in valid])
                    if withdraw=='later':c.execute('delete from law where t=?',(later,))
                    with c:
                        if c.execute('select 1 from law where t=?',(dispatch,)).fetchone():
                            c.execute('insert into issued values (?)',(dispatch,))
                            sent=True
                reason='stale-at-writer'
                if sent:
                    with relay.ledger(root/'surface','B') as sink:
                        assert sink(pick,w(r,dispatch,pick,'B',taken))==F
                        arrived=dispatch
                        reason='settled'
        end=0 if event=='never' else 1
        back,_,_=relay.realized_move('return',end,True,None,kind,5)
        assert back is not None and w(r,34+back,'J','Side','59')=='59'
        return (pick,token,bool(taken),dispatch,arrived,back,reason)
    return phase

def main():
    cases=[
      (e,c,p,l,t,g,d)
      for (e,c,p) in (('before-relay','fresh','either'),('after-read','at-dispatch','either'),
                      ('after-read','fresh','either'),('before-relay','absent','either'),
                      ('before-relay','fresh','one'),('never','fresh','either'))
      for l,t,g,d in (('free','live','both','none'),('busy','live','both','none'),
                 ('edge','live','both','none'),('busy','live','early','none'),
                 ('busy','live','both','later'),('busy','lost','both','none'))
    ]
    counts=Counter()
    with Popen([sys.executable,'-I',str(relay.ROOT/'cops_relay_actor.py')],
               stdin=PIPE,stdout=PIPE,text=True) as child:
        def cops(obs,roles,kind):
            print(json.dumps([obs,roles]),file=child.stdin,flush=True)
            return json.loads(child.stdout.readline())
        for case in cases:
            with TemporaryDirectory() as td:
                outs=[]
                for k in ('checked','native-rifl'):
                    root=Path(td)/k;root.mkdir()
                    run_maps.Popen=NATIVE_POPEN if k=='checked' else compared_popen
                    try:
                        outs.append(relay.joined.first.trial(root,True,False,'success','separate',k,
                           scenario(root,case,relay.decision if k=='checked' else cops,
                                    schedule.direct if k=='checked' else schedule.published)))
                    finally:run_maps.Popen=NATIVE_POPEN
                assert outs[0]==outs[1],(case,outs)
                logs=[x.read_text() for x in (Path(td)/'native-rifl').rglob('native-index.calls')]
                assert any('recover ok' in x for x in logs) and any('finish ok' in x for x in logs)
                assert outs[0][0]==(True,True)
                ob=outs[0][-1]
                counts[ob[-1]]+=1
                counts['scheduled']+=ob[3] is not None
                if ob[-1]=='settled':
                    counts['restore-later']+=case[3]=='busy'
                    assert ob[3]==ob[4] and ob[5] in (3,5)
            print(json.dumps([case,*ob]),flush=True)
        child.stdin.close();assert child.wait(timeout=5)==0
    assert counts==Counter({"no-admitted-slot":9,"no-contact":18,"restore-later":3,"scheduled":9,"settled":6,"stale-at-writer":3})
    print(json.dumps(dict(sorted(counts.items()))))
if __name__=='__main__':main()
