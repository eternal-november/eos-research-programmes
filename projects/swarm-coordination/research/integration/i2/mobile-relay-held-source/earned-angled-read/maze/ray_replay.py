"""Native archived geometry and actual broker; no supplied whole-sweep sensor."""
from contextlib import contextmanager
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from subprocess import Popen,PIPE
import json,sys
from local_rays import A,Z,H,DIRECTIONS,SCENES,R,block,base,walls,look,reference,score,rank,route
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from radio_io import Radio

@contextmanager
def local_actor():
    with Popen([sys.executable,'-I',str(Path(__file__).with_name('ray_actor.py'))],
               stdin=PIPE,stdout=PIPE,text=True) as proc:
        def ask(*args):
            print(json.dumps(args),file=proc.stdin,flush=True)
            return json.loads(proc.stdout.readline())
        try:yield ask
        finally:
            proc.stdin.close()
            assert proc.wait(timeout=3)==0
            proc.stdout.close()

def test(h,erased,D):
    r=Radio(6)
    try:
        with local_actor() as actor:
            given=r.send('1.25','P','J',b'R',erased)[2] if h!=2 else None
            output=actor('start',given.hex() if given else None,D)
            t=0
            while output[0]=='read':
                d=output[1]
                obs=look(h,d) # genuine ray at fixed local viewpoint in native SDF
                t+=1
                output=actor('measured',d,obs)
            assert output[0] in ('move','hold')
            arrival=None
            if output[0]=='move':
                path=tuple(tuple(p) for p in output[1])
                assert path[0]==A and path[-1]==Z
                for p,q in zip(path,path[1:]):
                    assert q in base[p] and not block(p,q,walls+SCENES[h],R)
                arrival=t+len(path)-1
                assert arrival<=D
                assert r.send(str(Q(4+arrival)),'J','B',b'S')[2]==b'S'
            assert r.send(str(Q(5+D)),'Side','Far',b'D')[2]==b'D'
            return arrival

    finally:r.close()

def main():
    # A center hit test cannot qualify occupancy over the footprint.
    assert all(look(h,0) is None for h in H)
    assert all(not block(A,Z,walls,R) and block(A,Z,SCENES[h],R) for h in (-1,1))
    assert len(route(H))-1==29
    DSET=(2,3,29,30,31)
    for B,D in product((H,H[:-1]),DSET):
        checked=score(B,DIRECTIONS,0,D)
        options=reference(B,DIRECTIONS,0,D)
        assert rank(checked,D)==min(rank(p,D) for p,_ in options)
    n=0
    for h,e,D in product(H,(False,True),DSET):
        B=H[:-1] if h!=2 and not e else H
        got=test(h,e,D)
        assert got==dict(score(B,DIRECTIONS,0,D))[h]
        n+=1
    assert n==40
    assert dict(score(H[:-1],DIRECTIONS,0,3))=={-1:None,0:3,1:None}
    assert dict(score(H[:-1],DIRECTIONS,0,29))=={-1:29,0:29,1:29}
    assert dict(score(H[:-1],DIRECTIONS,0,31))=={-1:30,0:3,1:31}
    print('40 actual local-policy/native telemetry episodes match exhaustive finite action menus')
    print('centre ray misses both blockers; two paid off-axis looks plus qualified retirement admit the shortcut')
    print('29-cut bypass guarantees service; 31-cut menu admits a faster clear branch without dropping fallback')
    print('missing retirement cannot qualify a still-moving footprint; independent diagnostic always served')
if __name__=='__main__':main()
