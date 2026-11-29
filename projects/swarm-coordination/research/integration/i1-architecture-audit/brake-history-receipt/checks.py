from pathlib import Path
from contextlib import closing
from tempfile import TemporaryDirectory
from subprocess import run
import json,sqlite3,sys
from coordinator import plant,open_db
from certificate import decoded

HERE=Path(__file__).resolve().parent
def issue(db,log,t,k,a,e,crash):
    call=run([sys.executable,'-B',str(HERE/'coordinator.py'),
        *map(str,(log,db,t,k,a,int(e),'direct',int(crash)))],capture_output=True,text=True)
    assert call.returncode==(73 if crash else 0),call.stderr
    return None if crash else json.loads(call.stdout)
def request(db,p='reader',inc='A.0',s=0,g=0,a=1):
    out=run([sys.executable,'-B',str(HERE/'certificate.py'),*map(str,(db,p,inc,s,g,a))],
            check=True,capture_output=True,text=True)
    return json.loads(out.stdout)
def one(root,erasures):
    root.mkdir();db=root/'actuator';log=root/'coordinator';side=root/'independent'
    assert plant(db,'start')==plant(side,'start','side')=='ready'
    with closing(sqlite3.connect(db)) as c,c:
        c.execute('create table history_scope(principal,incarnation,slot,epoch,action)')
        c.execute("insert into history_scope values ('reader','A.0',0,0,1)")
        c.execute("create table terminal_scope(principal,incarnation)")
        c.execute("insert into terminal_scope values ('reader','A.0')")
    initial_result=None
    for t,a in enumerate((1,1,-1,-1)):
        if t in (1,2):
            assert plant(db,'replace',t,3)=='replaced'
        p=issue(db,log,t,min(t,2),a,t in erasures,t<3)
        if t==0:
            # Test oracle only: captures historical output before further
            # effects. Later runtime query cannot read this snapshot.
            full,_=plant(db,'evaluate')
            initial_result=full[:4]
        if t==1:assert plant(side,'apply',0,0,1,0,'direct')==[0,0,-1,1]
        if t==3:assert p[:2]==[0,0] and p[3]==4
    terminal=plant(db,'evaluate')[0]
    assert terminal[:2]==[0,0] and terminal[3:]==[4,2,3]
    assert plant(db,'apply',0,0,1,0,'direct')==['denied']
    assert plant(db,'evaluate')[0]==terminal
    bit=request(db)
    assert bit in (0,1)
    assert decoded(bit)==initial_result
    # Independent direct finite decoder uses only the same returned bit.
    assert ([1,1,0,1] if bit else [0,1,1,1])==initial_result
    for args in [('other','A.0',0,0,1),('reader','B.0',0,0,1),
                 ('reader','A.0',1,0,1),('reader','A.0',0,2,1),
                 ('reader','A.0',0,0,-1)]:
        assert request(db,*args) is None
    with closing(open_db(log)) as l:
        journal=[l.execute(q).fetchall() for q in ('select * from sent order by slot','select * from replies')]
    assert len(journal[0])==4 and len(journal[1])==1
    with closing(sqlite3.connect(db)) as c,c:
        c.execute('delete from effects')
    assert request(db) is None
    qp=run([sys.executable,'-B',str(HERE/'certificate.py'),str(db),'reader','A.0'],
           check=True,capture_output=True,text=True)
    g=json.loads(qp.stdout)
    assert g==terminal[2]
    if len(erasures)<=1:
        assert g in (2,4,6) and decoded(int(g==2))==initial_result
    return terminal,journal,initial_result,bit
with TemporaryDirectory() as tmp:
    a=one(Path(tmp)/'a',(0,2)); b=one(Path(tmp)/'b',(1,3))
    assert a[:2]==b[:2] and a[2:]!=b[2:]
    print('same full terminal and coordinator journal:',a[0])
    print('exact old outputs restored with source bit:',a[2:],b[2:])
    print('two-loss traces: side stops 2; historical read denies all 10 mismatches')
    for erasure in [(),*((j,) for j in range(4))]:
        one(Path(tmp)/('one'+str(erasure)),erasure)
    print('five zero/one-loss source cases: exact final-gap decoding works after erasure log deletion')
