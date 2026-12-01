"""Native evidence under real sender and receiver charges; modeled joint route law."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import ExitStack,closing
from itertools import product
import json,sys,os
from concurrent.futures import ProcessPoolExecutor
PARENT=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(PARENT))
from episode import RUNTIME,launch,radio,Radio

def run(folder,arm,cost,early,deploy,offer,permit,mode):
    folder.mkdir()
    with ExitStack() as st:
        policy='require' if mode=='early-only' else 'fallback'
        f=st.enter_context(launch(folder/'finance','fund.py',arm,policy,9,3,'none'))
        old=st.enter_context(launch(folder/'holder','holder.py',RUNTIME,'old',cost))
        n=st.enter_context(launch(folder/'entrant','holder.py',RUNTIME,'new',3))
        data=st.enter_context(launch(folder/'data','holder.py',RUNTIME,'diagnostic',0))
        care=st.enter_context(launch(folder/'protected','holder.py',RUNTIME,'diagnostic',0))
        b=st.enter_context(closing(Radio(6)))
        original=data('earlier-effect')
        assert original and len(data('audit')[1])==1
        qualify=None
        early_ok=None
        if mode=='paired':
            qualify=radio(b,'4','P','C','63',not permit)[1]=='63'
        if mode!='deployment':
            early_cut='4.625' if mode=='bad-timing' else '4.375'
            early_ok=radio(b,early_cut,'C','Far',original,not early)[1]==original
            assert early_ok==early
        assert radio(b,'4.875','P','J','44')[1]=='44'
        independent=care('earlier-effect')
        side=radio(b,'5.5','Side','Far',independent)[1]==independent
        assert len(care('audit')[1])==1
        if mode=='bad-timing':
            assert bool(side)==(not early)
            return dict(mode=mode,protected=side,early=early_ok),b.tape
        assert side
        emission=old('disclose',policy,9)
        tx,stamped=radio(b,'6','C','J',emission)
        f('read-evidence','C','J',stamped)
        if mode=='intrusive':
            qualify=radio(b,'6.125','P','C','63',not permit)[1]=='63'
            assert qualify==permit
        tender=f('offer')
        charged,heard=radio(b,'6.25','J','C',tender,not offer)
        A=bool(heard)
        assert charged and A==(offer and not (mode=='intrusive' and qualify))
        if mode=='late-paired':
            qualify=radio(b,'6.375','P','C','63',not permit)[1]=='63'
            assert qualify==(permit and not A)
        if mode=='deployment' or (mode in ('paired','late-paired','intrusive') and qualify):
            lx,lxread=radio(b,'6.625','C','Far',original,not deploy)
            live=bool(lxread)
            assert live==(cost==3 and deploy)
        else:
            lx=live=None
        if mode=='deployment':
            disposed=old('choose','J','C',heard)
            rooted=radio(b,'7.75','C','J',disposed[1])[1]
            assert rooted and f('observe-old','C','J',rooted)
            grant=radio(b,'9','J','B',f('entrant-offer'))[1]
            result=n('entrant-effect','J','B',grant)
            exact=radio(b,'10.125','B','J',result)[1]
            acted=f('observe-entrant','B','J',exact)
            assert acted==A
        else:
            # A survey of the live input records is not itself permission
            # to issue the new effect. Same-source native input marks end
            # before that effect could drive any of these observations.
            acted=None
        assert len(n('audit')[1])==int(bool(acted))
        return dict(mode=mode,prior_type=cost,early=early_ok,admitted_probe=qualify,
                    protected=True,offer=A,old_disclosure=stamped,tx=lx,live=live,
                    new_effect=acted),b.tape

def compare(args):
    with TemporaryDirectory() as d:
        a,b=[run(Path(d)/x,x,*args) for x in ('compiled','direct')]
        assert a==b
    return dict(key=args,read=a[0],native=[(r,[v[0],v[1],v[2].hex() if v[2] else None]) for r,v in a[1]])

def main():
    data={}
    atoms=list(product((0,3),(False,True),(False,True),(False,True),(False,True)))
    cases=[(*a,m) for a in atoms for m in ('early-only','paired','deployment','late-paired')]
    parallel=int(os.getenv('SOURCE_JOBS','1'))
    use=ExitStack()
    with use:
        if parallel>1:
            ex=use.enter_context(ProcessPoolExecutor(parallel))
            result=ex.map(compare,cases)
        else:result=map(compare,cases)
        for case,v in zip(cases,result):
            data[case]=v
            print(json.dumps(v,sort_keys=True),flush=True)
    for cost,e,d,a,s in atoms:
        if s:
            deploy=data[cost,e,d,a,s,'deployment']['native']
            paired=data[cost,e,d,a,s,'paired']['native']
            sub=lambda b:[line for line in b if 6<=float(line[0].split()[0])<=6.625]
            assert sub(deploy)==sub(paired)
    for truth in (False,True):
        v=compare((3,True,truth,True,True,'intrusive'))
        assert v['read']['offer'] is False
        print(json.dumps(v,sort_keys=True),flush=True)
    for e in (False,True):
        v=compare((3,e,False,True,True,'bad-timing'))
        print(json.dumps(v,sort_keys=True),flush=True)
if __name__=='__main__':main()
