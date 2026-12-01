"""Joined civil recovery, two-map physical observation, report, fresh egress."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from itertools import product,pairwise
from contextlib import contextmanager,ExitStack
import sys,json

ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT),str(ROOT/'foot/maze')]
import joined
import survey_world as w
from map_support import HOME,SITE,CLAIM,support,read
FRAME='53070c010201'

def wire(r,t,u,v,x,blocked=False):
    return joined.first.radio_send(r,str(t),u,v,x,blocked)

@contextmanager
def custody(root,role):
    root.mkdir()
    with Popen([sys.executable,'-I',str(ROOT/'contact_roles.py'),role],
               stdin=PIPE,stdout=PIPE,text=True,cwd=root) as p:
        def accept(u,v,data):
            print(json.dumps([u,v,data] if data else None),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        try:yield accept
        finally:
            p.stdin.close();assert p.wait(timeout=4)==0;p.stdout.close()

def reporting(r,root,t,forward,cut):
    # When the directed contact ceases at the modeled cut, a longer path
    # loses its direct report window despite safe physical arrival.
    outage=cut is not None and t>=cut
    with ExitStack() as st:
        B=st.enter_context(custody(root/'dest','surface'))
        A=st.enter_context(custody(root/'side','carry'))
        status=B('J','B',wire(r,t,'J','B',FRAME,outage))
        held=False
        if forward:
            # A failed send still consumes charged sender credit.
            ts=str(t+1.125)
            receipt=A('J','A',wire(r,ts,'J','A',FRAME))
            held=bool(receipt)
            if receipt:
                after=t+2.125
                assert after<=31
                reply=B('A','B',wire(r,str(after),'A','B',receipt))
                assert reply==('same-exact-result' if status=='settled' else 'settled')
                status=reply
    return 'delivered' if status else 'custodied' if held else 'outstanding'

def realized_move(direction,world,reserved,scope_packet,kind,deadline):
    S=support[world]
    start,finish=(HOME,SITE) if direction=='out' else (SITE,HOME)
    def sweep(xs):
        path=tuple(map(tuple,xs))
        for u,v in pairwise(path):
            e=w.edge(u,v)
            assert not reserved or e!=CLAIM
            assert scope_packet or e!=CLAIM
            assert e in S[1] and not w.block(u,v,S[0],w.R)
        return path
    with Popen([sys.executable,'-I',str(ROOT/'map_actor.py'),direction],
               stdin=PIPE,stdout=PIPE,text=True) as p:
        def ask(x):
            print(json.dumps(x),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        tag,prefix=ask([kind,scope_packet,deadline])
        assert tag=='inspect'
        a=sweep(prefix);assert a[0]==start
        # Only the physical observer knows which of the two maps is active.
        obs=read(a[-1],S)
        tag,obj=ask(obs)
        b=sweep(obj) if tag=='move' else ()
        if b:assert b[0]==a[-1] and b[-1]==finish and len(a)+len(b)-1<=deadline
        else:assert tag=='pending'
        p.stdin.close();assert p.wait(timeout=4)==0;p.stdout.close()
    return ((len(a)+len(b)-1) if b else None, obs, a+b[1:])

def phase(root,there,back,scope,forward,cut,deadline,grant_loss=True):
    def callback(r,shared,opened,kind):
        # Same real previous physical effects supply a new admitted order.
        assert opened and shared('read')==(0,1,3,4)
        if grant_loss:
            assert wire(r,'12.875','P','J','56070c010201',True) is None
            assert wire(r,'14.125','P','J','56070c010201',True) is None
        assert wire(r,'14.25','B','Far','58')=='58'
        # Independent local owner retains its standing claim or transmits
        # an actually scoped release. This authority law persists across
        # the stage's geometry change; the ray cannot supply permission.
        reserved=scope=='retain'
        got=None if reserved else wire(r,'15.5','C','J','52070c010201',scope=='erased')
        peer=['C','J',got] if got else None
        outbound,hint,p=realized_move('out',there,reserved,peer,kind,7)
        if outbound is None:return outbound,None,None,hint,None,False
        # The second plant transition is installed at the stable survey pose
        # after inspection but before the first settlement attempt. The
        # actor sees neither the selected world nor this intervention schedule.
        assert not w.block(SITE,SITE,support[back][0],w.R)
        change=any(w.edge(u,v) not in support[back][1] for u,v in pairwise(p))
        status=reporting(r,root,21+outbound,forward,cut)
        # The return actor must obtain new evidence; old geometry is not proof.
        if grant_loss:
            assert wire(r,'34','P','J','59070c010201',True) is None
        come,second,_=realized_move('return',back,reserved,peer,kind,deadline)
        if come is not None:assert wire(r,34+come,'J','Side','59')=='59'
        return outbound,status,come,hint,second,change
    return callback

def main():
    complete=reports=exited=stale=n=0
    # Fold two exact maps in both orders; vary current hold, time and forwarding.
    for there,back,scope,forward,deadline in product((0,1),(0,1),('retain','release','erased'),(False,True),(4,5)):
        held=scope!='release'
        with TemporaryDirectory() as td:
            got=[]
            for k in ('checked','direct'):
                p=Path(td)/k;p.mkdir()
                got.append(joined.first.trial(p,True,False,'success','separate',k,
                          phase(p,there,back,scope,forward,26,deadline)))
        assert got[0]==got[1] and got[0][0]==(True,True)
        o,st,b,r0,r1,changed=got[0][-1]
        assert o==(3 if there==0 else None if held else 7)
        if o is not None:
            assert st==('delivered' if there==0 or forward else 'outstanding')
            assert b==(3 if back==0 else None if held or deadline<5 else 5)
        if there==0 and back==1:assert changed
        stale+=changed
        complete+=st=='delivered' and b is not None
        reports+=st=='delivered'
        exited+=b is not None
        n+=1
    assert (n,reports,exited,complete)==(48,28,20,17)
    print(n,reports,exited,complete,stale,flush=True)
if __name__=='__main__':main()
