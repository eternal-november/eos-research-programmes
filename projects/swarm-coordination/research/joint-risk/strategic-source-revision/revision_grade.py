"""Score the same fixed law, without revising a previously incurred failure."""
from fractions import Fraction as Q
from itertools import product
import sys,json
from pathlib import Path
data={}
for line in Path(sys.argv[1]).read_text().splitlines():
    a=json.loads(line);key=tuple(a['case'])
    assert key not in data
    data[key]=a['source']
assert len(data)==48
for p in (Q(0),Q(2,3),Q(1)):
    for phase in ('no-amendment','prospective','live-rebook','live-too-late','live-fixed-old-window','live-erased'):
        high=low=original=0
        for cost,L,A in product((3,0),(False,True),(False,True)):
            link=p if cost==3 else 1-p
            mass=Q(1,2)*(link if L else 1-link)*(Q(3,4) if A else Q(1,4))
            r=data[cost,L,A,phase]
            a,b=r['risk_event']
            high+=mass*int(a or b)
            low+=mass*int(b)
            original+=mass*int(a)
        baseline=1-Q(3,8)*p
        expected=1-p/2 if phase=='live-rebook' else 1 if phase=='live-fixed-old-window' else baseline
        assert high==expected and original==1-p/2
        assert low==(0 if phase=='live-rebook' else 1 if phase=='live-fixed-old-window' else Q(1,4))
        print(p,phase,'old',original,'new',low,'joint',high)
assert data[3,True,False,'live-too-late']['first_terminal']=='performed'
assert data[3,True,True,'live-fixed-old-window']['retirement_receipt'] is None
