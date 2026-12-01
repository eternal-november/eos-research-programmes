"""Use one installed rule across opposite orders of contact and context change."""
import json,sys
from contextlib import contextmanager
from pathlib import Path
from subprocess import Popen,PIPE,run
from tempfile import TemporaryDirectory
from run_maps import joined,wire,realized_move,support,read,SITE,FRAME
from live_relay_actor import visible
ROOT=Path(__file__).resolve().parent

@contextmanager
def ledger(root,role):
    root.mkdir()
    with Popen([sys.executable,'-I',str(ROOT/'live_custody_actor.py'),role],
               cwd=root,stdin=PIPE,stdout=PIPE,text=True) as p:
        def accept(sender,frame):
            obs=[sender,role,frame] if frame else None
            print(json.dumps(obs),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        try:yield accept
        finally:
            p.stdin.close()
            assert p.wait(timeout=4)==0

def decision(obs,roles,kind):
    p=run([sys.executable,'-I',str(ROOT/'live_relay_actor.py')],check=True,text=True,
          input=json.dumps([obs,roles,kind])+'\n',capture_output=True)
    return json.loads(p.stdout)

def scenario(root,event,cue,permissions,charged):
    def phase(r,shared,opened,kind):
        # Both old duties are installed in the same running source.
        assert opened and shared('read')==(0,1,3,4)
        assert wire(r,'14.25','B','Far','58')=='58'
        moves,old,_=realized_move('out',0,True,None,kind,7)
        assert moves is not None and 4<=moves<=7  # Old direct contact ended at cut 25.
        ta=21+moves
        assert wire(r,ta,'J','B',FRAME,True) is None
        # The interface of the robot is the new physical local reading only.
        # It does not receive the environment event order or world indices.
        at_read=int(event=='before-relay')
        at_relay=int(event in ('before-relay','after-read'))
        # The source can hand a read to the dispatching endpoint at the
        # send cut, if that locally qualified port is actually installed.
        # Ordinary earlier reads do not survive a subsequent map change.
        resolver={'fresh':lambda:read(SITE,support[at_read]),
                  'at-dispatch':lambda:read(SITE,support[at_relay]),
                  'stale-control':lambda:old,'absent':lambda:None}
        obs=resolver[cue]()
        selected=decision(obs,permissions,kind)
        if charged:assert wire(r,ta+1.0625,'J','Side','77')=='77'
        arrival=None
        if selected:
            truth=visible(support[at_relay],selected)
            with ledger(root/'local-custody',selected) as take,ledger(root/'surface','B') as surface:
                recv=take('J',wire(r,ta+1.125,'J',selected,FRAME,not truth))
                if recv:
                    assert ta+2.125<=31
                    assert surface(selected,wire(r,ta+2.125,selected,'B',recv))==FRAME
                    arrival=str(ta+2.125)
        # Early and late events have the same return world and both need
        # fresh local evidence at the authority that moves the robot.
        end=0 if event=='never' else 1
        back,_,_=realized_move('return',end,True,None,kind,5)
        if back:assert wire(r,34+back,'J','Side','59')=='59'
        return (selected,arrival,back)
    return phase

CASES=(
    ('before-relay','fresh',('A','Surface2'),False,('Surface2','28.125',3)),
    ('after-relay','fresh',('A','Surface2'),False,('A','28.125',3)),
    ('never','fresh',('A','Surface2'),False,('A','28.125',5)),
    ('before-relay','stale-control',('A','Surface2'),False,('A',None,3)),
    ('before-relay','fresh',('A',),False,(None,None,3)),
    ('before-relay','absent',('A','Surface2'),False,(None,None,3)),
    ('before-relay','fresh',('A','Surface2'),True,('Surface2',None,3)),
    ('after-read','fresh',('A','Surface2'),False,('A',None,3)),
    ('after-read','at-dispatch',('A','Surface2'),False,('Surface2','28.125',3)),
)

def assess(x):
    event,cue,permissions,charged=x
    assert event in ('never','before-relay','after-read','after-relay')
    assert cue in ('fresh','at-dispatch','absent','stale-control') and type(charged) is bool
    assert type(permissions) in (tuple,list) and set(permissions)<= {'A','Surface2'}
    assert len(set(permissions))==len(permissions)
    results=[]
    with TemporaryDirectory() as d:
        for arm in ('checked','direct'):
            root=Path(d)/arm;root.mkdir()
            results.append(joined.first.trial(root,True,False,'success','separate',arm,scenario(root,*x)))
    assert results[0]==results[1]
    old,*_,tape,ob=results[0]
    assert old==(True,True)
    assert int(bool(ob[1]))==sum(1 for s,z in tape if s.split()[2]=='B' and s.split()[3]==FRAME and z[1])
    return ob

if __name__=='__main__':
    if len(sys.argv)==2:
        o=json.loads(Path(sys.argv[1]).read_text())
        if set(o)!={'event','cue','roles','charged'}:
            raise ValueError('unexpected private assessment fields')
        print(json.dumps(assess((o['event'],o['cue'],o['roles'],o['charged']))))
    else:
        for *x,want in CASES:
            ob=assess(x)
            assert ob==want,(x,ob,want)
            print(json.dumps([*x,*ob]),flush=True)
