from hashlib import sha256
from pathlib import Path
import json,sys

want={
 # actual written closure roles, prospective addition placement, received
 # certificate, attempted provider, charged/delivered payload.
 'fixed':({'A':True,'B':False},'J',None,'B',[1,1],False),
 'nomove':({'A':True,'B':False},None,'B','B',[1,1],False),
 'transferred':({'A':False,'B':True},None,'A','A',[1,1],True),
 'ticket-lost':({'A':False,'B':False},None,'A','A',[1,1],False),
 'local-payment-old':({'A':True,'B':False},'J','B','B',[1,0],False),
 'local-payment-new':({'A':False,'B':True},'J','A','A',[1,0],True),
 'split-old':({'A':True,'B':False},'Side','B','B',[1,1],False),
 'split-new':({'A':False,'B':True},'Side','A','A',[1,1],True),
 'third-old':({'A':True,'B':False,'R':False},'J',None,'R',[1,1],False),
 'third-new':({'A':False,'B':True,'R':False},'J',None,'R',[1,1],True),
 'third-contended':({'A':False,'B':True,'R':False},'J',None,'R',[0,0],True),
 'default-old':({'A':True,'B':False},'J',None,'B',[1,1],False),
 'default-new':({'A':False,'B':True},'J',None,'B',[0,0],True),
}
names=[f'item{i}' for i in range(9,0,-1)]
seen=set()
for row in Path(sys.argv[1]).read_text().splitlines():
    r=json.loads(row)
    name,outcome=r['case'],r['outcome']
    logical=(name,outcome)
    assert logical not in seen and outcome in ('before','after')
    seen.add(logical)
    phase,paid,notice,provider,answer,installed=want[name]
    [t]=r['tape']
    assert (t['locals'],t['place'],t['proof'],t['provider'],t['answer'],t['installed'])==(phase,paid,notice,provider,answer,installed)
    source=int(outcome=='after')*3
    assert t['source_rank']==source and t['cut']==45
    assert t['rank']==(source if answer[1] else None)
    assert r['finish']==((78 if outcome=='before' else 76) if answer[1] else None)
    assert [n for _tick,n in r['native']]==names[:(9 if answer[1] else source)]
    assert all(x[0]>=45 for x in r['native'])
    assert sum(x[0]==45 for x in r['native'])==source
    shared=t['shared'];assert shared==(name=='third-contended')
    assert any(line.split()[1:4]==['J','Side' if shared else 'C','44494147'] and record[:3]==[1,1,'44494147'] for line,record in r['frames'])
    assert any(line.split()[1:4]==['Side','P','51'] and record[:3]==[1,1,'51'] for line,record in r['frames'])
    assert any(line.split()[1:4]==['P','Side','53'] and record[:3]==[1,1,'53'] for line,record in r['frames'])
    assert any(line.split()[1:3]==['B','J'] and line.split()[4]=='1' and record[2] is None for line,record in r['frames'])
    # One J data request and one genuinely unaffordable second query.
    browser=[record for line,record in r['frames'] if line.split()[1]=='J' and line.split()[3]=='3f']
    assert len(browser)==2 and browser[0][:3]==([1,0,None] if shared else [1,1,'3f']) and browser[1][:3]==[0,0,None]
    if paid:
        dest='J' if paid=='J' else 'Surface2'
        assert any(line.split()[1:4]==['Far',dest,'41474544'] and record[:3]==[1,1,'41474544'] for line,record in r['frames'])
    print(json.dumps(dict(case=name,outcome=outcome,physical_committed=source,
          finish=r['finish'],provider=provider,old_service=r['finish'] is not None,
          native_equal_trace=sha256(row.encode()).hexdigest()),sort_keys=True,separators=(',',':')))
assert seen=={(x,b) for x in want for b in ('before','after')}
