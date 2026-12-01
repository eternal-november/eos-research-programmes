"""Causal joined comparison, with the same guard and same two-cut menu."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import joined
from permit_schedule import direct,published

def overlay():
    # Keep the original checked episode untouched outside this one insertion.
    p=Path('joined.py')
    s=p.read_text()
    a="def continue_after(root,rebinding,can_defer,allow_detour,permit_regime):"
    b="def continue_after(root,rebinding,can_defer,allow_detour,permit_regime,schedule,slots):"
    assert s.count(a)==1
    s=s.replace(a,b)
    a="raw=first.radio_send(r,'12.875','P','J',offered,permit_regime=='erased')"
    b="""candidate=schedule(slots,permit_regime=='charged')
            if candidate is not None:
                raw=first.radio_send(r,candidate,'P','J',offered,permit_regime=='erased')"""
    assert s.count(a)==1
    s=s.replace(a,b)
    Path('_joined_elastic.py').write_text(s)

def main():
    overlay()
    from _joined_elastic import first,continue_after
    cases=[
        (old,other,'success',when,hold,True,load,late)
        for old,other in ((False,True),(True,False))
        for (when,hold),load,late in product((('inside',True),('before',True),('inside',False)),
                                            ('valid','charged'),(False,True))
    ]
    cases += [
        (True,False,'revoked','inside',True,True,'charged',True),
        (False,True,'revoked','inside',True,True,'charged',True),
        (True,False,'success','after',True,True,'erased',True),
        (False,True,'success','after',True,True,'stale',True),
        (False,True,'success','before',True,False,'charged',True),
        (False,True,'reply-lost','inside',True,True,'charged',True),
    ]
    count=normal=restored=native_calls=0
    for old,other,mode,when,hold,alt,load,late in cases:
        slots=('12.875','13.0') if late else ('12.875',)
        with TemporaryDirectory() as p:
            x=[]
            for name,schedule in (('checked',direct),('native-rifl',published)):
                root=Path(p)/name;root.mkdir()
                x.append(first.trial(root,old,other,mode,'separate',name,
                             continue_after(root,when,hold,alt,load,schedule,slots)))
            traces=list((Path(p)/'native-rifl').rglob('native-index.calls'))
            assert traces  # An independent working old effect path uses the real native index every run.
            native_calls+=sum(len(f.read_text().splitlines()) for f in traces)
        assert x[0]==x[1],(old,other,mode,when,hold,alt,load,late)
        complete,opened,left,right,_rt,_wire,tail=x[0]
        assert complete[1]
        admissible=opened and (load=='valid' or load=='charged' and late)
        assert tail[0]==admissible
        arrive=tail[1][0] if admissible else None
        assert arrive==(3 if hold and when!='before' else 31 if alt else None) if admissible else arrive is None
        count+=1
        normal+=arrive is not None
        if load=='charged' and arrive is not None:
            assert late and '13.0' in {row.split()[0] for row,out in _wire if out[2]==bytes.fromhex('56070c010201')}
            restored+=1
    assert (count,normal,restored)==(30,19,7),(count,normal,restored)
    assert native_calls>=100,native_calls
    print('30 paired joined episodes; native RIFL result index and pinned MOSAIC model match the checked stack')
    print('19 full completions, including 7 restored by the equally available later permit cut')
    print('no recovery inflated by expired authority, refused path, unread status or a lost/stale permit')
if __name__=='__main__':main()
