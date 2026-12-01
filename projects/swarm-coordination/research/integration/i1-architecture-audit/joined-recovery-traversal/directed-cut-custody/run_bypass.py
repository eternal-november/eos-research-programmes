"""Authored development cases; actual footprint, charged report, no hidden panel input."""
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import Popen,PIPE
from itertools import product
import sys,json
import joined
from shape_policy import H,optic,removed,MAIN,A,Z
from world import edge,block,panel,walls,R

def local(root,h,loss,may):
    def phase(r,route,opened,kind):
        assert opened and route('read')==(0,1,3,4)
        raw=joined.first.radio_send(r,'12.875','P','J','56070c010201',loss)
        # Launcher invokes the SAME pinned entry port when a packet arrives.
        state_dir=root/'route-entry'
        state_dir.mkdir()
        with Popen([sys.executable,'-I',str(joined.ROOT/'receive_entry.py')],
                   stdin=PIPE,stdout=PIPE,text=True,cwd=state_dir) as gate:
            msg=['P','J',raw] if raw else None
            verdict=gate.communicate(json.dumps(msg)+'\n',timeout=4)[0]
            assert gate.returncode==0
        admitted=json.loads(verdict)=='enter'
        def traverse(path):
            path=tuple(map(tuple,path))
            for u,v in zip(path,path[1:]):
                assert not block(u,v,walls+(panel(h),) if h is not None else walls,R)
                assert admitted or edge(u,v)!=MAIN
            return len(path)-1
        with Popen([sys.executable,'-I',str(joined.ROOT/'detour_actor.py')],
                   stdin=PIPE,stdout=PIPE,text=True) as p:
            print(json.dumps([admitted,may,kind]),file=p.stdin,flush=True)
            tag,url=json.loads(p.stdout.readline())
            if tag=='scan-after-prefix':
                cuts=traverse(url)+1
                print(json.dumps(optic(h)),file=p.stdin,flush=True)
                tag,url=json.loads(p.stdout.readline())
                assert tag=='move'
                cuts+=traverse(url)
            elif tag=='move':cuts=traverse(url)
            else:cuts=None
            p.stdin.close();assert p.wait(timeout=4)==0;p.stdout.close()
        diag=joined.first.radio_send(r,'13.125','B','Far','58')
        assert diag=='58'
        if cuts is not None:
            assert cuts<=32 and tuple(url[-1])==Z
            assert joined.first.radio_send(r,str(21+cuts),'J','B','53')=='53'
        return admitted,cuts
    return phase

def main():
    for h,loss,may in product(H,(False,True),(False,True)):
        with TemporaryDirectory() as d:
            x=[]
            for kind in ('checked','direct'):
                cwd=Path(d)/kind;cwd.mkdir()
                x.append(joined.first.trial(cwd,True,False,'success','separate',
                                             kind,local(cwd,h,loss,may)))
        assert x[0]==x[1]
        assert x[0][-1]==(not loss,1 if not loss else 32 if may else None)
    print('12 paired joined episodes: known short route with delivered permit, inspected bypass otherwise')
    print('both obstacle locations meet cut 32 even with the permit lost; blind common bypass needs 33')
    print('the protected short edge and independent diagnostic remain intact; absent fallback authority gives refusal')
if __name__=='__main__':main()
