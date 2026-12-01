"""Private modeled event vector; only actual qualified packet and ray reach actors."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,json
from run_maps import joined,phase
a=argparse.ArgumentParser()
a.add_argument('private_events')
r=json.loads(Path(a.parse_args().private_events).read_text())
if (set(r)!={'out_model','back_model','claim','forward','return_cut'}
    or any(type(r[k]) is not int or r[k] not in (0,1) for k in ('out_model','back_model'))
    or r['claim'] not in ('retain','release','erased') or type(r['forward']) is not bool
    or type(r['return_cut']) is not int or r['return_cut'] not in (4,5)):
    raise ValueError('private vector outside admitted envelope')
with TemporaryDirectory() as d:
    x=[]
    for arm in ('checked','direct'):
        p=Path(d)/arm;p.mkdir()
        x.append(joined.first.trial(p,True,False,'success','separate',arm,
           phase(p,r['out_model'],r['back_model'],r['claim'],r['forward'],True,r['return_cut'])))
    assert x[0]==x[1] and x[0][0]==(True,True)
    o,report,t,obs,back,stale=x[0][-1]
    print(json.dumps({'survey':o,'reported':report,'returned':t,
                     'complete':report=='delivered' and t is not None,
                     'observations':[obs,back],'old_path_invalid':stale},sort_keys=True))
