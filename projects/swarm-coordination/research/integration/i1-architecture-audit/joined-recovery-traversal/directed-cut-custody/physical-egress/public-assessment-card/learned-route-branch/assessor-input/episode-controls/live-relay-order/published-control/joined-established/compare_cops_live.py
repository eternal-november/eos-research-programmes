"""Compare joined local COPS motion/report flow and actual RIFL recovery."""
import json,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
import live_relay as relay
import run_maps
ORIGINAL=relay.decision
NATIVE_POPEN=run_maps.Popen
def compared_popen(argv,*args,**kw):
    if Path(argv[-2]).name=='map_actor.py':
        argv=[*argv[:-2],str(relay.ROOT/'cops_route_actor.py'),argv[-1]]
    return NATIVE_POPEN(argv,*args,**kw)
def rounds(child,cases):
    def cops(obs,roles,kind):
        print(json.dumps([obs,roles]),file=child.stdin,flush=True)
        return json.loads(child.stdout.readline())
    for *x,want in cases:
        out=[]
        with TemporaryDirectory() as temp:
            for arm,port in (('candidate',ORIGINAL),('comparison',cops)):
                root=Path(temp)/arm;root.mkdir()
                relay.decision=port
                run_maps.Popen=NATIVE_POPEN if arm=='candidate' else compared_popen
                try:
                    out.append(relay.joined.first.trial(root,True,False,'success','separate',
                        'checked' if arm=='candidate' else 'native-rifl',relay.scenario(root,*x)))
                finally:
                    relay.decision=ORIGINAL
                    run_maps.Popen=NATIVE_POPEN
            logs=[f.read_text() for f in (Path(temp)/'comparison').rglob('native-index.calls')]
            assert any('recover ok' in s for s in logs) and any('finish ok' in s for s in logs)
            assert not list((Path(temp)/'candidate').rglob('native-index.calls'))
        assert out[0]==out[1],(x,out)
        assert out[0][0]==(True,True) and out[0][-1]==want
        print(json.dumps([*x,*want]),flush=True)
if __name__=='__main__':
    cases=relay.CASES if len(sys.argv)==1 else (('before-relay','fresh',('A','Surface2'),False,('A','28.125',3)),)
    with Popen([sys.executable,'-I',str(relay.ROOT/'cops_relay_actor.py')],
               stdin=PIPE,stdout=PIPE,text=True) as child:
        rounds(child,cases)
        child.stdin.close()
        assert child.wait(timeout=5)==0
