"""One live two-island prelude, then independent survey, report, egress scoring."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from decimal import Decimal
from run_maps import joined, phase, FRAME

from nominal import trial as nominal_trial

ADVANCE_MAX=Decimal(31)
CASES=(
    ('end-to-end-no-fault',1,1,None,False,5),
    ('nominal-downstream',1,1,None,False,5),
    ('reachability-only',0,0,None,False,5),
    ('contact-only',1,1,25,False,5),
    ('combined-without-relay',0,0,25,False,5),
    ('combined-with-relay',0,0,25,True,5),
    ('second-change-before-report',0,1,25,True,4),
    ('second-change-but-too-tight',1,0,24,True,4),
    ('same-second-change-with-slack',1,0,24,True,5),
)
def score(x):
    old,admitted,*_,tape,details=x
    # Check delivery at the actual receiver, not custody or a transmit attempt.
    rx=[]
    tx_bytes=rx_bytes=0
    for raw,(send,received,payload,_,_) in tape:
        stamp,src,dst,msg,*_=raw.split()
        if send:
            tx_bytes+=len(bytes.fromhex(msg))
        if received:
            rx_bytes+=len(bytes.fromhex(msg))
        if received and dst=='B' and msg==FRAME and src in ('J','A'):
            assert payload==bytes.fromhex(msg)
            rx.append(Decimal(stamp))
    survey,report,returned,hint,fresh,old_invalid=details
    assert old==(True,True) and admitted and survey is not None
    assert bool(rx)==(report=='delivered')
    on_time=bool(rx and min(rx)<=ADVANCE_MAX)
    return (survey,str(min(rx)) if rx else '-',returned,old_invalid,on_time and returned is not None,tx_bytes,rx_bytes)

def assess(case):
    name,out,back,contact,relay,limit=case
    with TemporaryDirectory() as t:
        got=[]
        for arm in ('checked','direct'):
            root=Path(t)/arm;root.mkdir()
            if name=='end-to-end-no-fault':
                got.append(nominal_trial(root,arm,phase(root,out,back,'release',relay,contact,limit,grant_loss=False)))
            else:
                got.append(joined.first.trial(root,True,False,'success','separate',arm,
                    phase(root,out,back,'erased',relay,contact,limit)))
        assert got[0]==got[1]
        if name=='end-to-end-no-fault':
            assert all(row[0].split()[-2]=='0' and row[1][0:2]==(1,1) for row in got[0][-2])
    return score(got[0])

if __name__=='__main__':
    for sample in CASES:
        print(json.dumps([sample[0],*assess(sample)]),flush=True)
