"""Assessment side: private realized conditions are never passed to the actors."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from os import environ
import json,sys
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT),str(ROOT/'foot/maze')]
from typed_scope import A,Z,H,select,model_durations
from _typed_exit import joined,local,permits,exit_phase
from run_contact import disposition

def one(case):
    if set(case)!={'out_panel','return_panel','permit_loss','return_offer','return_bypass','report_link','forward','deadline'}:
        raise ValueError('unrecognized private assessment fields')
    i,j=case['out_panel'],case['return_panel']
    if not all(type(a) is int and 0<=a<len(H) for a in (i,j)):
        raise ValueError('fault outside public support')
    loss,ret,may,radio,forward,D=(case[x] for x in
                ('permit_loss','return_offer','return_bypass','report_link','forward','deadline'))
    if any(type(x) is not bool for x in (loss,may,forward)) or ret!='old' and type(ret) is not bool:
        raise ValueError('unknown control or offer')
    if type(D) is not int or D not in (32,33) or radio not in (
                'normal','direct-cut','both-cut','outbound-cut','late-direct-cut','direct-cut-tight'):
        raise ValueError('outside registered cut envelope')
    with TemporaryDirectory() as f:
        out=[]
        for arm in ('checked','direct'):
            p=Path(f)/arm;p.mkdir()
            out.append(joined.first.trial(p,True,False,'success','separate',arm,
                        local(p,H[i],loss,True,permits,
                              exit_phase(radio,forward,H[j],ret,may,D,arm))))
        assert out[0]==out[1]
    assert out[0][0]==(True,True)
    admitted,cuts,result=out[0][-1]
    if result is not None:
        status,back,stale=result
    else:status=back=stale=None
    return {'grant':admitted,'survey_at':cuts,'report':status,
            'egress_cost':back,'complete':status=='delivered' and back is not None,
            'stale_outward_path':stale,'protected_service':out[0][0]}

def calibration():
    out=select(A,Z,'checked')
    back=select(Z,A,'checked')
    assert out==select(A,Z,'direct') and back==select(Z,A,'direct')
    out_cost=model_durations(A,Z,'direct')
    egress=model_durations(Z,A,'direct')
    case=lambda p,q,loss,ret,radio,D:{
        'out_panel':p,'return_panel':q,'permit_loss':loss,
        'return_offer':ret,'return_bypass':True,'report_link':radio,'forward':True,'deadline':D}
    if out is None:
        tests=[case(0,0,False,True,'normal',32),case(0,0,False,'old','normal',32),
               case(0,0,True,False,'normal',33)]
    else:
        tests=[case(i,j,loss,ret,radio,D) for (i,j),(loss,ret,radio,D) in product(
            ((1,2),(2,1)),((True,False,'direct-cut',32),(True,False,'outbound-cut',33),
                         (True,True,'late-direct-cut',32),(False,'old','normal',32)))]
    outputs=[one(t) for t in tests]
    assert sum(x['grant'] for x in outputs)==sum(not t['permit_loss'] for t in tests)
    for t,r in zip(tests,outputs):
        expected_move=out_cost[H[t['out_panel']]] if t['permit_loss'] else 1
        assert r['survey_at']==expected_move,(t,r,out_cost)
        if expected_move is None:
            assert r['report'] is None and r['egress_cost'] is None
            continue
        if t['return_offer'] is True:rt=1
        elif back is not None and back[0]<=t['deadline']:rt=egress[H[t['return_panel']]]
        else:rt=None
        assert r['egress_cost']==rt,(t,r,rt)
    print(len(tests),out[0] if out else None,back[0] if back else None,
          sum(r['report']=='delivered' for r in outputs),
          sum(r['egress_cost'] is not None for r in outputs),
          sum(r['complete'] for r in outputs),
          sum(r['stale_outward_path'] is True for r in outputs),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--case',help='private selected case file, not a controller input')
    a=p.parse_args()
    if a.case:print(json.dumps(one(json.loads(Path(a.case).read_text())),sort_keys=True))
    else:calibration()
