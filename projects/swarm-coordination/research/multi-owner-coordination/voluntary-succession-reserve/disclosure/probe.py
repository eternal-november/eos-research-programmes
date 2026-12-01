"""Strategic withholding shapes the native evidence and successor episode."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing,ExitStack
from itertools import product
import json,sys
BASE=Path(sys.argv[1]).resolve()
HERE=Path(__file__).resolve().parent
# Reuse the documented port/transport helpers with this harness's own actors.
from subprocess import Popen,PIPE
from contextlib import contextmanager
sys.path.insert(0,str(BASE/'held/input'))
from radio_io import Radio
from protocol import quote,pack,OLD

@contextmanager
def port(path,script,*args):
    path.mkdir()
    p=Popen([sys.executable,'-I',str(HERE/script),*map(str,args)],cwd=path,stdin=PIPE,stdout=PIPE,text=True)
    try:
        def cmd(*args):
            print(json.dumps(args),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        yield cmd
    finally:
        p.stdin.close(); assert p.wait(timeout=5)==0; p.stdout.close()

def send(r,t,a,b,x,lost=False):
    if x is None:return None
    got=r.send(t,a,b,bytes.fromhex(x),lost)[2]
    return None if got is None else got.hex()

def trial(path,arm,cost,cap,policy,mode,truthful=False,publisher="none",recognized_right=True):
    path.mkdir()
    with ExitStack() as s:
        old=s.enter_context(port(path/'old','holder.py',BASE,'old',cost))
        new=s.enter_context(port(path/'new','holder.py',BASE,'new',3))
        safe=s.enter_context(port(path/'diag','holder.py',BASE,'diagnostic',0))
        fund=s.enter_context(port(path/'fund','fund.py',arm,policy,cap,3,publisher if recognized_right else 'none'))
        who='C'
        radio=s.enter_context(closing(Radio(6)))
        # A real earlier charged independent publication remains intact.
        assert send(radio,'4.875','P','J','44')=='44'
        e=safe('earlier-effect'); assert send(radio,'5.5','Side','Far',e)==e
        emitted=pack(0x62,OLD,5-cost) if truthful else old('disclose',policy,cap)
        if emitted is None and publisher!='none':
            p=s.enter_context(port(path/'qualified-publisher','prepared_record.py',publisher,cost,
                                   'recognized' if recognized_right else 'no-access'))
            emitted=p('qualified disclosure','J')
            who=publisher
        seen=send(radio,'5.875' if mode=='charged' else '6',who,'J',emitted,mode=='erased')
        recognized=fund('read-evidence',who,'J',seen)
        proposal=fund('offer')
        got=send(radio,'6.25','J','C',proposal)
        status,proof=old('choose','J','C',got)
        actual_old=send(radio,'7.625','C','J',proof)
        assert fund('observe-old','C','J',actual_old)==('retirement-due' if status=='retired' else 'exercise-due')
        grant=send(radio,'9','J','B',fund('entrant-offer'))
        work=new('entrant-effect','J','B',grant)
        reported=send(radio,'10.125','B','J',work)
        paid=fund('observe-entrant','B','J',reported)
        assert paid==bool(work)==(status=='retired') and len(safe('audit')[1])==1
        assert len(old('audit')[1])==int(status=='performed') and len(new('audit')[1])==int(bool(work))
        return (emitted,recognized,proposal,status,bool(work),fund('audit')),radio.tape

for k in product((3,0),(6,9),('require','fallback'),('clear','charged','erased')):
    cost,cap,policy,mode=k
    with TemporaryDirectory() as d:
        a,b=[trial(Path(d)/m,m,*k) for m in ('compiled','direct')]
    assert a==b
    x=a[0];need=5-cost
    if cap==9 and policy=='fallback' and cost==3:assert x[0] is None and x[2]==quote(5) and x[4]
    if policy=='require' and mode!='clear':assert x[1] is None and x[2] is None and not x[4]
    if policy=='require' and mode=='clear' and cap>=need+4:assert x[1]==need and x[2]==quote(need) and x[4]
    print(json.dumps(dict(case=k,source=x[:5],reserve=x[5])))
with TemporaryDirectory() as d:
    # Truthful-as-given emission is a diagnostic, not the strategically
    # matched baseline; it changes payoffs even with the same opportunity.
    x=trial(Path(d)/'forced','compiled',3,9,'fallback','clear',True)[0]
    assert x[2]==quote(2)
print('a truthful cheap source record loses three credits versus strategic silence under the high fallback')

for source,mode,recognized in product(('A','Side'),('clear','charged','erased'),(True,False)):
    with TemporaryDirectory() as td:
        x,y=[trial(Path(td)/arm,arm,3,9,'fallback',mode,False,source,recognized)
                for arm in ('compiled','direct')]
    assert x==y
    obtained=recognized and mode=='clear' and source=='A'
    assert x[0][1]==(2 if obtained else None)
    assert x[0][2]==quote(2 if obtained else 5) and x[0][4]
    print(json.dumps(dict(case='qualified-independent-publisher',source=source,
           physical=mode,recognized_scope=recognized,heard=x[0][1],offer=x[0][2],done=x[0][4])))
