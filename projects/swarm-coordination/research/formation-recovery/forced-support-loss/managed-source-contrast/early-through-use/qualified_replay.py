"""Finite emergency joining at actual cuts of the published point-mass runs."""
from itertools import product
from pathlib import Path
import json,sys
from contextlib import closing
from early import ROOT,setup,cuts,qualified,ACCEL,USE
from crash_adapter import opportunity,is_connected
sys.path.insert(0,str(ROOT/'transport'))
from radio_io import Radio
N=('J','A','B','C','Surface2','Private','Far')
DUTY=0.035
RF_MODES=('delivered','lost','expired','unrelated-booking')

def report(e,qualified,mode):
    u,v=(N[x] for x in e)
    with closing(Radio(6)) as r:
        independent=r.send('0.03125','Side','P',b'Q')[2]
        assert independent==b'Q'
        if mode=='unrelated-booking':
            assert r.send('0.0625','Side',u,b'RPT42')[2]==b'RPT42'
        certificate=(r.send('0.125',v,u,bytes((1,int(mode!='expired'))),
                            mode=='lost')[2] if qualified else None)
        ok=certificate==b'\x01\x01'
        # Published publication uses the candidate edge only if the earlier
        # finite certificate covers the epoch and the whole settlement use.
        got=r.send('0.625',u,v,b'44')[2] if ok else None
        assert not got or got==b'44'
        return ok, bool(got),r.tape

def assessment(s,c,r,k,dead,e,policy,method):
    out=[qualified(s,c,r,k,dead,e,m,True,policy,method) for m in ('stationary','coast')]
    if any(a!='yes' for a,_ in out):return False,out
    a=[v[3] for _,v in out]
    return min(a)>=DUTY,out

def main():
    count=ok=link_only=coast_joint=0
    for dim in (2,3):
        s,c,r=setup(dim)
        assert s.dt*USE>0.625
        for q in s.leave_requests:
            start,end,e=cuts(dim,s,r,q)
            alive,possible,est=opportunity(s,r,start-1,q.robot)
            # In these supplied phases the selected pair has no substitute
            # reachable cross-component path immediately before its first cut.
            assert not is_connected(alive,possible)
            alive,possible,est=opportunity(s,r,start,q.robot)
            assert not is_connected(alive,est) and is_connected(alive,possible)
            a,clip=assessment(s,c,r,start,q.robot,e,'clip','bezier')
            exact,_=assessment(s,c,r,start,q.robot,e,'clip','polynomial')
            assert a and exact
            cone,_=assessment(s,c,r,start,q.robot,e,'clip','cone')
            assert not cone
            native,no=assessment(s,c,r,start,q.robot,e,'native','bezier')
            assert not native and all(s=='actuator-bound' for s,_ in no)
            coast,parts=assessment(s,c,r,start,q.robot,e,'coast','polynomial')
            assert all(a=='yes' for a,_ in parts)
            # A lost thrust authority does not erase a proven old link-only
            # service. Only the additional mobility-scoped result is held.
            assert report(e,True,'delivered')[1]
            assert report(e,coast,'delivered')[1]==coast
            link_only+=1;coast_joint+=int(coast)
            print(json.dumps(dict(dimension=dim,failed=q.robot,edge=e,first=start,
                  managed=end,acceleration_limit=ACCEL,clip=clip,stricter_sweep_qualifies=a,
                  zero_control_repositions=coast,conservative_cone_qualifies=cone)),flush=True)
            for mode in RF_MODES:
                x=report(e,a,mode); y=report(e,exact,mode)
                assert x==y and x[0]==x[1]==(mode=='delivered')
                count+=1;ok+=x[1]
            assert not report(e,False,'delivered')[1]
    assert (count,ok,link_only,coast_joint)==(16,4,4,1)
    print('16 matched native reports; four settled; four preceding-cut no-path controls')
    print('zero-control fallback retains the older link-only report in four fixtures; one qualifies the additional motion')
if __name__=='__main__':main()
