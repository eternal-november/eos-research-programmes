"""Joined clock, actual older native effects, local footprint authority, and charged receipts."""
import json,sys,sqlite3
from contextlib import closing
from fractions import Fraction as Q
from relay_slot_solver import published
from itertools import product,pairwise
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
BASE=Path(sys.argv[1]).resolve()
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE),str(BASE/'held'),str(BASE/'foot/maze')]
import _while_partitioned as old
import world
PANELS=(((0,2),(0,3)),((0,2),(1,2)))
scope_code={'west':'570c01040101','east':'570c01040102','wide':'570c01040103'}

def one(folder,prior,right_prior,receiver_mode,decl,observed,actual,deadline,arm,report_late=False,onset=0):
    source_arm='checked' if arm=='checked' else 'direct'
    def early(r,route):
        live=old.radio_send(r,'9.625','P','J',scope_code[decl],observed=='lost')
        p=run([sys.executable,'-I',str(HERE/'route_local.py'),str(BASE),arm],
              cwd=folder,input=json.dumps([['P','J',live] if live else None,deadline])+'\n',
              text=True,capture_output=True,check=True)
        word=tuple(map(tuple,json.loads(p.stdout)))
        # The local actor never sees this source-side world check or the gate status.
        assert route('read')[0]==1
        expiry=9.625+deadline/8
        results=[]
        with closing(sqlite3.connect(folder/'survey.sqlite')) as db:
            with db:db.execute('create table visited(c integer primary key,x int,y int)')
            for k,(a,b) in enumerate(pairwise(word),1):
                # The old holder is allowed to install its associated panel
                # during the disconnected traverse, after the first move.
                scene=() if k<=onset else (world.panel(PANELS[actual]),)
                assert world.edge(a,b) in world.E and not world.block(
                    a,b,world.walls+scene,world.R)
                t=9.625+k/8
                assert t<=expiry and t<10.625
                with db:db.execute('insert into visited values(?,?,?)',(k,*b))
                results.append(t)
            if word:assert tuple(db.execute('select x,y from visited order by c desc limit 1'))==((0,4),)
        return len(word)-1 if word else None, tuple(results)
    def finish(r,route,done,kind):
        # The earned survey movement already ran while the joint hold was
        # active. A separate durable receipt supports reporting; a route
        # opening alone can never manufacture it.
        with closing(sqlite3.connect(folder/'survey.sqlite')) as db:
            ends=tuple(db.execute('select x,y from visited order by c desc limit 1'))
        if ends!=((0,4),):return done,tuple(route('read')),None
        # Installed old sender booking is shared evidence, not the result of
        # checking whether the earlier packet actually arrived. The potential
        # earlier offer at 10.5 precedes that booked job: there is no second
        # opportunity before this modeled joint deadline.
        candidates=(Q('10.5'),Q('11.625'),Q('11.875'))
        # A missing late contact is known at the offer as part of the
        # declared transport schedule; it never cancels the older booking.
        if report_late: candidates=candidates[:-1]
        booked=Q('10.625')
        legal=tuple(t for t in candidates if abs(t-booked)>1)
        when=(published(legal,()) if legal else None) if arm=='actual-cops' else next(iter(legal),None)
        result=old.radio_send(r,str(float(when)),'J','P','580c01040201') if when is not None else None
        assert result==('580c01040201' if when is not None else None)
        return done,tuple(route('read')),(str(when),result) if result else None
    x=old.trial(folder,prior,right_prior,receiver_mode,'separate',source_arm,finish,early)
    phase=x[-1]
    report_times=[s for s in phase[1]]
    assert x[0][1] and len(x[3][2][1])==1
    assert x[0][0]==x[1]==(receiver_mode=='success')
    if phase[0] is not None:
        assert report_times and report_times[-1]<10.625
    return x

def pair(item):
    n,case,d=item
    l,h,old_read,(decl,heard,actual,deadline),onset=case
    result=[]
    for arm in ('checked','actual-cops'):
        folder=Path(d)/f'{n}-{arm}'
        folder.mkdir()
        result.append(one(folder,l,h,old_read,decl,heard,actual,deadline,arm,onset=onset))
    assert result[0]==result[1],(case,result)
    x=result[0]
    assert x[-1][0]==({0:4,1:2}[actual] if
        heard=='arrived' and decl!='wide' and deadline>={0:4,1:2}[actual] else None)
    arrived=x[-1][0] is not None
    assert bool(x[-2][2])==arrived
    return json.dumps(dict(case=case,early_cuts=x[-1][0],
        receipt_local=x[0],shared_release=x[1],survey_report=x[-2][2]))

def main():
    cases=tuple(product((False,True),(False,True),('success','reply-lost'),
                        (('west','arrived',0,4),('east','arrived',1,4),
                         ('wide','arrived',0,4),('wide','arrived',1,4),
                         ('west','arrived',0,3),('west','lost',0,4)),(0,1)))
    assert len(cases)==96
    with TemporaryDirectory() as d:
        args=((i,c,d) for i,c in enumerate(cases))
        import os
        if os.getenv('ISOLATED_JOBS','1')!='1':
            from concurrent.futures import ProcessPoolExecutor
            with ProcessPoolExecutor(int(os.environ['ISOLATED_JOBS'])) as pool:
                for answer in pool.map(pair,args):print(answer,flush=True)
        else:
            for item in args:print(pair(item),flush=True)
    with TemporaryDirectory() as d:
        x=[]
        for arm in ('checked','actual-cops'):
            q=Path(d)/arm;q.mkdir()
            x.append(one(q,True,True,'success','west','arrived',0,4,arm,True))
        assert x[0]==x[1] and x[0][-1][0]==4
        assert x[0][-2]==(True,(0,1,3,4),None),x[0][-2]
        print(json.dumps(dict(cutoff='only-incompatible-slots',early_cuts=4,report_pending=True)))
if __name__=='__main__':main()
