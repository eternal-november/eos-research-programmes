"""A potential tighter live cap interacts with the older native window."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import ExitStack,closing
from itertools import product
import json,os
from episode import RUNTIME,launch,radio,Radio

PHASES=('no-amendment','prospective','live-rebook','live-too-late','live-fixed-old-window','live-erased')

def trial(folder,arm,cost,old_link,first_offer,phase):
    folder.mkdir()
    with ExitStack() as S:
        f=S.enter_context(launch(folder/'finance','fund.py',arm,'fallback',9,3,'none'))
        old=S.enter_context(launch(folder/'old','holder.py',RUNTIME,'old',cost))
        new=S.enter_context(launch(folder/'new','holder.py',RUNTIME,'new',3))
        independent=S.enter_context(launch(folder/'independent','holder.py',RUNTIME,'diagnostic',0))
        original=S.enter_context(launch(folder/'prior-physical','holder.py',RUNTIME,'diagnostic',0))
        r=S.enter_context(closing(Radio(6)))
        assert radio(r,'4.875','P','J','44')[1]=='44'
        diag=independent('earlier-effect')
        assert radio(r,'5.5','Side','Far',diag)[1]==diag
        heard=radio(r,'6','C','J',old('disclose','fallback',9))[1]
        f('read-evidence','C','J',heard)
        tender=f('offer')
        first=radio(r,'6.25','J','C',tender,not first_offer)[1]
        original_result=original('earlier-effect')
        duty=radio(r,'6.625','C','Far',original_result,not old_link)[1]
        # A receiver-local older exercise can become actual before the
        # amended request. Even a physically delivered duplicate cannot undo it.
        disposition=old('choose','J','C',first) if phase=='live-too-late' else None
        amend=radio(r,'7.125','P','J',('55' if phase=='prospective' else '54') if phase!='no-amendment' else None,
                    phase=='live-erased')[1]
        retry=radio(r,'7.375','J','C',tender if amend=='54' else None)[1]
        if disposition:
            same=old('choose','J','C',retry) if retry else disposition
            assert same==disposition
        else:
            disposition=old('choose','J','C',first or retry)
        window=('8.25' if amend is not None and phase!='live-fixed-old-window' else '7.75')
        actual=radio(r,window,'C','J',disposition[1])[1]
        rooted=f('observe-old','C','J',actual)
        grant=radio(r,'9','J','B',f('entrant-offer'))[1]
        output=radio(r,'10.125','B','J',new('entrant-effect','J','B',grant))[1]
        ack=f('observe-entrant','B','J',output)
        assert len(independent('audit')[1])==1 and len(original('audit')[1])==1
        assert bool(duty)==(cost==3 and old_link)
        assert (actual is None)==(phase=='live-fixed-old-window')
        assert ack==((first_offer or phase=='live-rebook') and phase!='live-fixed-old-window')
        return dict(amend=amend,retirement_receipt=rooted,old_service=bool(duty),new_service=ack,independent=True,
                    first_terminal=disposition[0],risk_event=[not bool(duty),not ack]),r.tape,old('audit'),new('audit')

def pair(case):
    with TemporaryDirectory() as t:
        a,b=[trial(Path(t)/arm,arm,*case) for arm in ('compiled','direct')]
    assert a==b
    return dict(case=case,source=a[0])
if __name__=='__main__':
    cases=list(product((3,0),(False,True),(False,True),PHASES))
    n=int(os.getenv('SOURCE_JOBS','1'))
    if n>1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(n) as ex:
            for v in ex.map(pair,cases):print(json.dumps(v))
    else:
        for case in cases:print(json.dumps(pair(case)))
