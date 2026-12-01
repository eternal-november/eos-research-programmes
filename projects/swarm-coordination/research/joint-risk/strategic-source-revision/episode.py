"""Native delivery and effect episodes under a declared finite response law."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import ExitStack,closing,contextmanager
from itertools import product
from subprocess import Popen,PIPE
import json,sys,os
HERE=Path(__file__).resolve().parent
RUNTIME=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(RUNTIME/'held/input'))
from radio_io import Radio

@contextmanager
def launch(folder,source,*args):
    folder.mkdir()
    p=Popen([sys.executable,'-I',str(HERE/source),*map(str,args)],cwd=folder,
            stdin=PIPE,stdout=PIPE,text=True)
    try:
        def rpc(*row):
            print(json.dumps(row),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        yield rpc
    finally:
        p.stdin.close(); assert p.wait(timeout=4)==0; p.stdout.close()

def radio(r,t,src,dst,frame,erasure=False):
    if frame is None:return False,None
    q,_,got,*_=r.send(t,src,dst,bytes.fromhex(frame),erasure)
    return bool(q),got.hex() if got is not None else None

def trial(folder,arm,cost,old_link,offer_link,policy,prebooked,tight=False):
    folder.mkdir()
    with ExitStack() as st:
        f=st.enter_context(launch(folder/'finance','fund.py',arm,policy,9,3,'none'))
        c=st.enter_context(launch(folder/'holder','holder.py',RUNTIME,'old',cost))
        n=st.enter_context(launch(folder/'entrant','holder.py',RUNTIME,'new',3))
        l=st.enter_context(launch(folder/'old-report-source','holder.py',RUNTIME,'diagnostic',0))
        s=st.enter_context(launch(folder/'protected-service-source','holder.py',RUNTIME,'diagnostic',0))
        b=st.enter_context(closing(Radio(6)))
        original=l('earlier-effect')
        assert original and len(l('audit')[1])==1
        # Authorized earlier timing is an explicit calibration intervention,
        # not an action granted to any live policy in the late booking.
        old_tx,old_rx=(radio(b,'4.375','C','Far',original,not old_link) if prebooked else (None,None))
        assert radio(b,'4.875','P','J','44')[1]=='44'
        held=s('earlier-effect')
        assert held and radio(b,'5.5','Side','Far',held)[1]==held
        emission=c('disclose',policy,9)
        eval_tx,actual=radio(b,'6','C','J',emission)
        rec=f('read-evidence','C','J',actual)
        tender=f('offer')
        tender_tx,heard=radio(b,'6.25','J','C',tender,not offer_link)
        if not prebooked:
            old_tx,old_rx=radio(b,'6.625','C','Far',original,not old_link)
        chosen,old_disposition=c('choose','J','C',heard)
        received=radio(b,'7.625' if tight else '7.75','C','J',old_disposition)[1]
        if tight:
            assert policy=='fallback' and cost==3 and not prebooked
            assert not received
        else:
            assert received
        state=f('observe-old','C','J',received)
        assert state==(None if tight else ('retirement-due' if chosen=='retired' else 'exercise-due'))
        grant=radio(b,'9','J','B',f('entrant-offer'))[1]
        done=n('entrant-effect','J','B',grant)
        actual_result=radio(b,'10.125','B','J',done)[1]
        proof=f('observe-entrant','B','J',actual_result)
        assert proof==bool(done)==(offer_link and not tight) and bool(old_rx)==(old_link and (prebooked or emission is None))
        assert len(s('audit')[1])==1 and len(n('audit')[1])==int(offer_link and not tight)
        assert len(c('audit')[1])==int(not offer_link)
        return dict(emission=emission,stamp_tx=eval_tx,stamp_received=rec,
            old_tx=old_tx,old_got=bool(old_rx),physically_old=bool(original),
            tender=tender,tender_tx=tender_tx,renewed=proof,protected_diagnostic=True,
            obligation_failure=[not bool(old_rx),not proof]),b.tape,l('audit'),c('audit'),n('audit')

def pair(case):
    with TemporaryDirectory() as td:
        outs=[trial(Path(td)/arm,arm,*case) for arm in ('compiled','direct')]
    assert outs[0]==outs[1]
    return dict(case=case,source=outs[0][0])

def main():
    all_args=list(product((3,0),(False,True),(False,True),
                           ('require','fallback'),(False,True)))
    assert len(all_args)==32
    np=int(os.getenv('SOURCE_JOBS','1'))
    if np>1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(np) as ex:
            for row in ex.map(pair,all_args):print(json.dumps(row),flush=True)
    else:
        for case in all_args:print(json.dumps(pair(case)),flush=True)
    for link in (False,True):
        case=(3,link,True,'fallback',False,True)
        r=pair(case)
        assert r['source']['old_got']==link and not r['source']['renewed']
        print(json.dumps(r),flush=True)
if __name__=='__main__':main()
