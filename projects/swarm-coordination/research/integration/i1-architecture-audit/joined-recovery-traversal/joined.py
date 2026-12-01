"""One civil episode: old effect recovery, paid custody, and guarded traversal."""
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from subprocess import run
import json
import sys
ROOT=Path(__file__).parent
sys.path[:0]=[str(ROOT/'held'),str(ROOT/'foot/maze')]
import _recheck_join as first
import select_at_effect as sweep

class ScopedWindow:
    """Same native broker, later operation clock, no free receive window."""
    def __init__(self,wire,t0):self.wire=wire;self.t0=Fraction(t0)
    def send(self,t,*args,**kw):
        # Fraction -> exact decimal, all used cuts lie on eighths.
        x=self.t0+Fraction(t)
        assert x.denominator in (1,2,4,8)
        return self.wire.send(str(float(x)),*args,**kw)
    def close(self):pass

def continue_after(root,rebinding,can_defer,allow_detour,permit_regime):
    def stage(r,route,opened,kind):
        occupancy=route('read')
        assert occupancy==((0,1,3,4) if opened else (1,0,3,3))
        # The shared gate issues a new route permit only after actual
        # qualified receipt consumption and physical-route admission.
        raw=None
        if permit_regime=='charged':
            # An older mandatory one-byte diagnostic uses this receiver,
            # not another simulated broker. Its charged inclusive boundary
            # leaves fewer than six bytes at the grant deadline.
            assert first.radio_send(r,'11.875','P','J','44')=='44'
        if opened:
            offered='56070c010101' if permit_regime=='stale' else '56070c010201'
            raw=first.radio_send(r,'12.875','P','J',offered,permit_regime=='erased')
        # Actual arriving scoped permit, not the upstream verdict, is
        # the local entry interface. This survives loss after release.
        endpoint=root/'route-entry'
        endpoint.mkdir()
        input_frame=['P','J',raw] if raw is not None else None
        admitted=run([sys.executable,'-I',str(ROOT/'receive_entry.py')],
                     cwd=endpoint,input=json.dumps(input_frame)+'\n',
                     capture_output=True,text=True,check=True).stdout
        if json.loads(admitted)!='enter':
            assert first.radio_send(r,'13.125','B','Far','58')=='58'
            return False,None
        old=sweep.Radio
        try:
            sweep.Radio=lambda cap:ScopedWindow(r,'13')
            outcome,results,act=sweep.run(root/'crossing.sqlite',rebinding,
                    allow_detour,can_defer,'contingent' if kind=='checked' else 'direct')
        finally:
            sweep.Radio=old
        return True,(outcome,results,act)
    return stage

CASES=(
    # historic first effect, historic peer effect, read-path fault, aperture,
    # physical authority change, prior deadline permits hold, alternate, gate delivery lost
    (False,False,'success','separate','inside',True,True,'valid'),
    (True,False,'success','separate','before',True,True,'valid'),
    (False,True,'success','separate','never',True,True,'valid'),
    (True,True,'success','separate','after',True,True,'valid'),
    (True,False,'revoked','separate','never',True,True,'valid'),
    (False,True,'revoked','separate','never',True,True,'valid'),
    (False,False,'query-lost','separate','never',True,True,'valid'),
    (True,False,'reply-lost','separate','never',True,True,'valid'),
    (False,True,'inclusive','separate','never',True,True,'valid'),
    (True,True,'stale-key','separate','never',True,True,'valid'),
    (False,False,'success','tight','never',True,True,'valid'),
    (True,False,'success','separate','never',True,True,'erased'),
    (False,True,'success','separate','inside',False,True,'valid'),
    (True,False,'success','separate','before',True,False,'valid'),
    (False,True,'success','separate','never',True,True,'stale'),
    (True,False,'success','separate','never',True,True,'charged'),
)
EXPECT=(3,31,3,3,3,None,None,None,None,None,None,None,31,None,None,None)

def main():
    got=[]
    for old,peer,mode,cut,rebinding,hold,alternate,loss in CASES:
        with TemporaryDirectory() as where:
            arms=[]
            for name in ('checked','direct'):
                root=Path(where)/name
                root.mkdir()
                arms.append(first.trial(root,old,peer,mode,cut,name,
                    continue_after(root,rebinding,hold,alternate,loss)))
            assert arms[0]==arms[1]
        x=arms[0]
        assert x[0][1]
        armed,tail=x[-1]
        assert armed==(x[1] and loss=='valid')
        arrival=tail[0] if tail else None
        got.append(arrival)
        if tail is not None and arrival is not None and rebinding=='inside':
            assert tail[2]==((3 if hold else 2,),)
    assert tuple(got)==EXPECT
    print('16 paired joined civil episodes, two separately recovering effect sources and an actual contingent route decision')
    print('6 completed compound missions; every episode preserves the separate right local work')
    print('no entry from local receipts, stale permits, loss or the older diagnostic charge')
    print('required immediate rebind uses the allowed detour; no alternate right leaves the traversal pending')
if __name__=='__main__':main()
