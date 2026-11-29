"""Enumerate the declared maximal history family through real worker exits."""
from pathlib import Path
import sys
from subprocess import run
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import product
import json
import worker as w
from delivery import dispatch,TOKENS
HERE=Path(__file__).resolve().parent
def invoke(db,op,*args,crash=None):
    r=run([sys.executable,'-B',str(HERE/'worker.py'),sys.argv[1],str(db),op,*map(str,args)],
          capture_output=True,text=True)
    if crash is not None:
        assert r.returncode==crash,(op,args,r.stderr)
        return None
    assert r.returncode==0,r.stderr
    return json.loads(r.stdout) if r.stdout else None
def settle(db,key,at,crash,arm):
    dead={'none':None,'before':51,'after':52}
    return invoke(db,'apply',*key,at,crash,arm,crash=dead[crash])
def snapshot(db):
    return w.plant.snapshot(w.plant.native(db))
def one(path,prior,second,stale,crash,arm):
    db=w.j.connect(path);w.init(db)
    db.close()
    first=(10,0,0)
    if prior:
        settle(path,first,0,'after',arm)
    else:
        invoke(path,'ambient',0,'abort',crash=52)
    db=w.j.connect(path)
    before=snapshot(db)
    trace0=list(db.execute('select * from motion'))
    db.close()
    invoke(path,'transition',11,1,1)
    wire=dispatch(second,stale)
    assert wire[2]=='Q:s0' and (not second or wire[3]=='-')
    # This side duty is independent of the old operation and executes
    # before renewal, during the declared degraded operation interval.
    assert invoke(path,'ambient',3)[2:]==[3,4]
    if second=='early':
        invoke(path,'transition',10,2,2)
    first_read=tuple(invoke(path,'current'))
    assert first_read==((10,2,2) if second=='early' else (11,1,1))
    if second=='late':
        invoke(path,'transition',10,2,2)
        # A locally correct old observation cannot authorize a later effect.
        previous=settle(path,first_read,4,'none',arm)
        assert previous==(['historical',[1,0,2,1]] if prior else ['stale',None])
    final=tuple(invoke(path,'current'))
    assert final==((10,2,2) if second else (11,1,1))
    response=None
    if stale:
        assert TOKENS[wire[4]]==first
        response=settle(path,TOKENS[wire[4]],4,'none',arm)
        if prior:
            assert response==['historical',[1,0,2,1]]
        elif second and arm=='principal_only':
            assert response[0]=='fresh' and response[1][2:]==[3,1]
        else:
            assert response==['stale',None]
    # Crash before or after the actual new effect when still pending.
    # Already settled cases use ordinary exact historical return.
    pending=not prior and not (second and stale and arm=='principal_only')
    assert TOKENS[wire[5]]==TOKENS[wire[6]]==final
    first_reply=settle(path,TOKENS[wire[5]],5,crash if pending else 'none',arm)
    if pending and crash!='none':
        assert first_reply is None
    answer=settle(path,TOKENS[wire[6]],6,'none',arm)
    assert answer[0] in ('historical','fresh')
    db=w.j.connect(path)
    origin=db.execute('select actor,generation,physical,phase from origins').fetchone()
    out=w.j.resolved(db,w.OLD)
    assert answer[1]==out
    assert db.execute('select count(*) from receipt').fetchone()==(1,)
    assert w.plant.native(db).agents[3].x==3
    if prior:
        assert origin==(10,0,0,0) and out==[1,0,2,1]
    elif pending:
        at=6 if crash=='before' else 5
        assert origin==(*final,at)
        assert out[1:] == [final[2],2,final[2]+1]
    else:
        assert origin==(10,0,0,4) # unique, but credited an unauthorized act
    result=(origin,tuple(out),answer[0],tuple(tuple(z) for z in db.execute('select * from motion')))
    db.close()
    return (before,trace0),result,pending
def boundary():
    # At a tight cap the source-side effect does not occur after a crash
    # before commit if the remaining request cannot reach the worker.
    tight=dispatch('early',True,6)
    assert tight=={2:'Q:s0',3:'-',4:'P:a0',5:'Q:a2',6:'-'}
    assert dispatch('early',False,6)[6]=='Q:a2'
    with TemporaryDirectory() as d:
        path=Path(d)/'tight'
        db=w.j.connect(path);w.init(db);db.close()
        invoke(path,'ambient',0,'abort',crash=52)
        invoke(path,'transition',11,1,1)
        assert invoke(path,'ambient',3)[2:]==[3,4]
        invoke(path,'transition',10,2,2)
        assert settle(path,TOKENS[tight[4]],4,'none','core')==['stale',None]
        assert settle(path,TOKENS[tight[5]],5,'before','core') is None
        assert tight[6]=='-'
        db=w.j.connect(path)
        assert w.j.resolved(db,w.OLD) is None and w.plant.native(db).agents[3].x==3
        db.close()
    print('Native wire: side delivery survives failed primary; the tight-cap control loses the second authorized request and leaves the old duty pending')

def main():
    ct=Counter();prefixes={}
    for second,stale,crash in product((False,'early','late'),(False,True),('none','before','after')):
        for prior in (False,True):
            with TemporaryDirectory() as d:
                d=Path(d)
                act=one(d/'core',prior,second,stale,crash,'core')
                base=one(d/'direct',prior,second,stale,crash,'direct')
                ctrl=one(d/'bad',prior,second,stale,crash,'principal_only')
                assert act==base
                if not prior:prefixes[second,stale,crash]=act[0]
                else:assert act[0]==prefixes.pop((second,stale,crash))
                if second and stale and not prior:
                    assert ctrl[1]!=act[1];ct['revived_alias']+=1
                else:assert ctrl==act
                ct['worlds']+=1
                if act[2] and crash!='none':ct['actual recovery exits']+=1
    assert not prefixes
    boundary()
    print(json.dumps(ct,sort_keys=True))
if __name__=='__main__':main()
