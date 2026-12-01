"""Fixed-law joint risk at a real two-slot and one-debit relay port."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import live_relay as relay
from live_relay_actor import visible

LAW=('E','L')
SLOTS=('E','L')
POLICIES=(Q(0),Q(1,2),Q(1))

def old_fail(l,z):return z==(1 if l=='E' else 0)
def new_fail(action,z):return z!=(0 if action in ('E','both') else 1) if action!='hold' else True

def joined_event(l,z,a):
    return int(old_fail(l,z) or new_fail(a,z))

def formula(p,l,scope):
    if scope=='future':return Q(1,2)
    return 1-(p if l=='E' else 1-p)/2

def direct(p,l,scope,rows):
    return sum((p if a=='E' else 1-p)*Q(rows[l,z,a][0 if scope=='future' else 1],2)
               for z,a in product((0,1),SLOTS))

def policies(possible,doctrine,rows,mode):
    constraints=(('old',Q(3,4)),) if doctrine=='original' else (
                 (('old',Q(1,2)),) if doctrine=='tight-live' else
                 (('old',Q(3,4)),('future',Q(1,2))))
    def budget(p,l,s):
        return formula(p,l,s) if mode=='fold' else direct(p,l,s,rows)
    allowed=[p for p in POLICIES if all(budget(p,l,s)<=cap
                                        for l,(s,cap) in product(possible,constraints))]
    if not allowed:return None
    return max(allowed) # canonical deterministic tie-break after feasibility

def fixture(root,law,world,notice,plan,amend=None):
    def stage(r,shared,opened,kind):
        assert opened and shared('read')==(0,1,3,4)
        w=relay.wire;F=relay.FRAME
        assert w(r,'14.25','B','Far','58')=='58'
        older=w(r,'15.125','Q','Far','45',old_fail(law,world))
        assert (older is None)==old_fail(law,world)
        n,_,_=relay.realized_move('out',0,True,None,kind,7)
        assert n==5;n=21+n
        assert w(r,n,'J','B',F,True) is None
        obs=relay.read(relay.SITE,relay.support[1])
        name=relay.decision(obs,('A','Surface2'),kind)
        assert name and visible(relay.support[1],name)
        token=w(r,n+0.0625,'P',name,{'E':'65','L':'6c'}[law],notice=='lost')
        recognition={None:None,'65':'E','6c':'L'}[token]
        bind=None;late=None
        if amend:
            scope,when=amend
            payload={'tight-live':'54','prospective-and-original':'50'}[scope]
            if when in ('now','loss'):
                bind=w(r,n+0.09375,'P',name,payload,when=='loss')
        with relay.ledger(root/'local',name) as take:
            received=take('J',w(r,n+1.125,'J',name,F))
        assert received==F
        a=plan(recognition,bind)
        delivered=False
        # Real contact outcome is outside either policy's view.
        if a!='hold':
            with relay.ledger(root/'sink','B') as sink:
                if a in ('E','both'):
                    s=w(r,n+2.125,name,'B',received,world!=0)
                    delivered=sink(name,s)==F
                if a in ('L','both'):
                    s=w(r,n+2.25,name,'B',received,world!=1)
                    if a=='both':assert s is None # first sender charge survives even when erased
                    delivered=sink(name,s)==F or delivered
        if amend and when=='after':
            late=w(r,n+2.375,'P',name,payload)
            assert late==payload
        back,_,_=relay.realized_move('return',1,True,None,kind,5)
        assert back==3 and w(r,34+back,'J','Side','59')=='59'
        return a,int(not delivered),int(older is None or not delivered),recognition,back,bind,late
    return stage

def replay(law,world,notice,plan,amend=None):
    with TemporaryDirectory() as p:
        root=Path(p)
        a=relay.joined.first.trial(root,True,False,'success','separate','checked',
                                            fixture(root,law,world,notice,plan,amend))
        assert a[0]==(True,True)
        return a

def main():
    rows={}
    for l,z,a in product(LAW,(0,1),('E','L','both')):
        out=replay(l,z,'lost',lambda _,__:a)[-1]
        assert out[1:3]==(int(new_fail(a,z)),joined_event(l,z,a))
        rows[l,z,a]=out[1:3]
    for l,p,s in product(LAW,POLICIES,('old','future')):
        assert formula(p,l,s)==direct(p,l,s,rows)
    for s in ('old','future'):
        print(s,'E/L worst-support curves',[[str(formula(p,l,s)) for l in LAW] for p in POLICIES])
    print('absolute original minimax',min(max(formula(p,l,'old') for l in LAW) for p in POLICIES))
    for observed in (LAW,('E',),('L',)):
        for d in ('original','tight-live','prospective-and-original'):
            a=policies(observed,d,rows,'fold');b=policies(observed,d,rows,'table')
            assert a==b
            print('recognized',observed,d,'policy early probability',a)
    assert policies(LAW,'original',rows,'fold')==Q(1,2)
    assert policies(LAW,'tight-live',rows,'fold') is None
    # Exercise the view-selected alternatives on both physically distinct
    # histories, not just a numerical oracle under an assumed law.
    n=success=0
    for l,z,notice in product(LAW,(0,1),('valid','lost')):
        def act(choice,mode):
            p=policies((choice,) if choice is not None else LAW,'tight-live',rows,mode)
            return 'hold' if p is None else 'E' if p==1 else 'L'
        x=replay(l,z,notice,lambda b,_:act(b,'fold'))
        y=replay(l,z,notice,lambda b,_:act(b,'table'))
        assert x==y and x[-1][0]==(l if notice=='valid' else 'hold')
        n+=1;success+=x[-1][1]==0
    print(12,'raw source calibrations and',n,'same-access runtime pairs;',success,'actual new settlements under tightened live law')
    # Authority is an actual extra event. Its posted notice takes effect
    # for the choice only if received before it. A late notice does not
    # retroactively change the pre-existing score or bless past treatment.
    nn=effects=0
    for scope,when,l,z,coin in product(('tight-live','prospective-and-original'),
                        ('now','loss','after'),LAW,(0,1),(0,1)):
        def live(b,packet,mode):
            assert b is None
            doctrine={None:'original','54':'tight-live','50':'prospective-and-original'}[packet]
            p=policies(LAW,doctrine,rows,mode)
            if p is None:return 'hold'
            assert p==Q(1,2)
            return SLOTS[coin]
        # No scope disclosure is assumed when exercising the timing cut.
        x=replay(l,z,'lost',lambda b,c:live(b,c,'fold'),(scope,when))
        y=replay(l,z,'lost',lambda b,c:live(b,c,'table'),(scope,when))
        assert x==y
        ob=x[-1]
        assert bool(ob[-1])==(when=='after') and bool(ob[-2])==(when=='now')
        assert ob[0]==('hold' if scope=='tight-live' and when=='now' else SLOTS[coin])
        assert ob[2]==joined_event(l,z,ob[0])
        nn+=1;effects+=ob[1]==0
    print(nn,'paired live amendment schedules;',effects,'actual report deliveries without changing the older union')
    print('the second transmission cannot refund a first debit; newer criteria do not erase the older score')
if __name__=='__main__':main()
