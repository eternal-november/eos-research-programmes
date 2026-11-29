"""One primitive effect per call, with observation and re-planning at each cut."""
import json, subprocess,sys
from tempfile import TemporaryDirectory
from pathlib import Path
from native import *
from search import *
def normalize(x):
    return tuple(map(normalize,x)) if isinstance(x,list) else x
def invoke(db,op,*args):
    return json.loads(subprocess.check_output(
        [sys.executable,'-B',str(Path(__file__).resolve().with_name('worker.py')),str(db),op,*map(str,args)],text=True))
def refine(b,seen,mode):
    return frozenset(s for s in b if view(s,mode)==normalize(seen))
def one(path,q,mode,request):
    assert invoke(path,'init')=='ready' and invoke(path,'first')=='applied'
    b=frozenset({first_rebind(initial())})
    assert refine(b,invoke(path,'view',mode),mode)==b
    assert request(b)==('enter',) or mode=='late'
    assert invoke(path,'issue',1,'enter',0)=='denied'
    assert invoke(path,'issue',1,'enter',1)=='applied'
    assert invoke(path,'fault',q)=='applied' # cannot be called before the native entry
    raw={n for s in b for n in transitions(s,'enter','normal')}
    assert len(raw)==2
    trace=['enter']
    b=refine(raw,invoke(path,'view',mode),mode)
    if mode=='late':
        assert len(b)==2 and request(b)==()
        # Lack of a joint guarantee does not preclude independent work.
        assert invoke(path,'issue',2,'wait',2)=='applied'
        out,_,receipts=invoke(path,'truth')
        assert out['work']==4 and [x[:2] for x in receipts]==[['D',2]]
        return tuple(trace),out['work']
    assert len(b)==1
    choice=request(b)
    assert choice==(('right',) if q=='north' else ('left',))
    for t in (2,3,4,5):
        a=request(b)[0]
        trace.append(a)
        if t==4:
            prior='west' if q=='south' else 'east'
            assert invoke(path,'issue',4,prior,1)=='denied'
        assert invoke(path,'issue',t,a,2)=='applied'
        pred={k for s in b for k in transitions(s,a,'normal')}
        b=refine(pred,invoke(path,'view',mode),mode)
        assert len(b)==1
    result,log,receipts=invoke(path,'truth')
    assert result==asdict_equivalent(next(iter(b))) and result['work']==7
    assert [x[:2] for x in receipts]==[['D',2],['O',5],['S',3]]
    assert json.loads(receipts[1][2])==[W if q=='north' else E,2,2]
    # Earlier applied effect survives the second change while both
    # coupled obligations remain pending.
    fault_row=[r for r in log if r[1].startswith('fault:')][0]
    st=json.loads(fault_row[2])
    assert st['work']==0 and st['image'][1][S][:2]==list(GATE)
    assert invoke(path,'issue',5,trace[-1],2)=='denied' # no repeated final slot
    return tuple(trace),result['work']

def asdict_equivalent(s):
    from dataclasses import asdict
    return json.loads(json.dumps(asdict(s)))
def main():
    with TemporaryDirectory() as tmp:
        for q in ('north','south'):
            for mode in ('timely','late'):
                p=Path(tmp)
                a=one(p/f'{q}-{mode}-a',q,mode,make(mode,'normal'))
                d=one(p/f'{q}-{mode}-b',q,mode,lambda b:direct(b,'normal',mode))
                assert a==d
                print(q,mode,a)
    with TemporaryDirectory() as tmp:
        p=Path(tmp)/'early-terminal'
        for cmd in (('init',),('first',),('issue',1,'enter',1),('fault','north'),
                    ('issue',2,'right',2),('issue',3,'exit',2),('stop',)):
            assert invoke(p,*cmd) in ('ready','applied')
        assert invoke(p,'issue',4,'west',2)=='denied'
        state,_,receipts=invoke(p,'truth')
        assert state['stopped'] and [x[0] for x in receipts]==['D','S']
    b=frozenset({first_rebind(initial())})
    for mode,g,t in [('timely','normal',5),('late','normal',5),
                     ('timely','early-stop',5),('timely','normal',4)]:
        p=make(mode,g,t)(b)
        assert p==direct(b,g,mode,t)
        assert bool(p)==(mode=='timely' and g=='normal' and t==5)
    print('Whole-window proof retains early stop, late observation and tightened deadline as losing families')
if __name__=='__main__':main()
