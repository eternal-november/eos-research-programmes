"""Native old measurements remain true, but a newly active writer changes their future use."""
from contextlib import contextmanager
from itertools import product
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
import json,sqlite3,sys
from local_rays import A,Z,H,look,route,base,block,walls,SCENES,R
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from radio_io import Radio
from compare import WORLD,policies

@contextmanager
def policy():
    with Popen([sys.executable,'-I',str(Path(__file__).with_name('_revise_actor.py'))],
                stdin=PIPE,stdout=PIPE,text=True) as proc:
        def ask(*row):
            print(json.dumps(row),file=proc.stdin,flush=True)
            return json.loads(proc.stdout.readline())
        try:yield ask
        finally:
            proc.stdin.close();assert proc.wait(timeout=3)==0;proc.stdout.close()

def wire(r,t,a,b,msg,erase=False):
    tx,rx,data,*_=r.send(t,a,b,msg,erase)
    assert tx and bool(rx)==(not erase)
    return data.hex() if data is not None else None

def trial(folder,rebound,notice_lost,denial_lost,D,first):
    radio=Radio(6)
    try:
        with policy() as ask,sqlite3.connect(folder/'scope.sqlite') as c:
            c.execute('create table authority(epoch int)')
            c.execute('insert into authority values(1)')
            given=wire(radio,'1.25','P','J',b'R')
            choice=ask('start',given,D,first)
            t=0
            while choice[0]=='read':
                d=choice[1]
                obs=look(0,d) # genuine exact old rays, before any reentry
                assert obs is None
                t+=1
                choice=ask('measured',d,obs)
            if first=='sense':assert t==2 and choice==['move',[list(A),list(Z)],1]
            else:assert t==0 and choice==['move',[list(q) for q in route(H)],1]
            if rebound:
                # Independently issued source transition invalidates
                # interval clearance; it does not make old rays untrue.
                with c:c.execute('update authority set epoch=2')
                told=wire(radio,'5.25','P','J',b'E',notice_lost)
                if told and first=='sense':choice=ask('changed-scope',told)
            else:
                told=None
            effect_epoch,=c.execute('select epoch from authority').fetchone()
            # Actual writer compares the proposal's declared epoch with
            # its own current state. It is not told who heard a message.
            short=choice[:2]==['move',[list(A),list(Z)]]
            late_denial=short and choice[2]!=effect_epoch
            if late_denial:
                assert effect_epoch==2 and len(choice[1])==2
                # At scoped writer, epoch-1 fast proposal cannot commit.
                denial=wire(radio,'6.5','A','J',b'N',denial_lost)
                t+=1
                choice=ask('writer-denial',denial)
            arrival=None
            if choice[0]=='move':
                path=tuple(tuple(p) for p in choice[1])
                for u,v in zip(path,path[1:]):
                    assert v in base[u] and not block(u,v,walls+SCENES[2 if rebound else 0],R)
                arrival=t+len(path)-1
                assert arrival<=D
                assert wire(radio,str(8+arrival),'J','B',b'S')=='53'
            else:assert choice[:2]==['hold',None]
            assert wire(radio,str(9+D),'Side','Far',b'D')=='44'
            return arrival,late_denial
    finally:radio.close()

def main():
    n=0
    native={}
    for rebind,notice_loss,denial_loss,D in product((False,True),(False,True),(False,True),(31,32)):
        with TemporaryDirectory() as p:
            arrival,denied=trial(Path(p),rebind,notice_loss,denial_loss,D,'sense')
        with TemporaryDirectory() as p:
            bypass,bd=trial(Path(p),rebind,notice_loss,denial_loss,D,'detour')
        assert not bd and bypass==29
        world='stable' if not rebind else 'notice' if not notice_loss else 'silent' if denial_loss else 'denial'
        pair=(arrival,bypass)
        assert native.setdefault((D,world),pair)==pair
        assert denied==(rebind and notice_loss)
        expect=3 if not rebind else 31 if not notice_loss else 32 if D==32 and not denial_loss else None
        assert arrival==expect
        n+=1
    assert n==16
    for D in (31,32):
        for E in WORLD:
            S=('stable',)+WORLD[E]
            results=[tuple(native[D,w][i] for w in S) for i in (0,1)]
            rank=lambda p:(p[0],sum(p))
            compiled=min((p for p in results if None not in p),key=rank)
            exact=min((p for p in policies(S,'start',D) if None not in p),key=rank)
            assert compiled==exact
    print('32 native runs including immediate detours; executable mode selection matches the exact local reference at cuts 31 and 32')
    print('16 local native-scope trajectories: old clear rays do not qualify a newly active future footprint')
    print('observed rebind preserves the 31-cut fallback; observing only a later denial needs 32')
    print('writer interlock makes no stale crossing; lost denial keeps survey pending and diagnostic served')
if __name__=='__main__':main()
