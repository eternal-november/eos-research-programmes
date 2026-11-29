from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3, subprocess, sys
from writer import select_and_apply, plant
from coordinator import plant as invoke, open_db

def run(root,grip,notice,lost,cut,crash):
    main,side,journal=(root/x for x in ('main','side','journal'))
    for p,args in [(main,()),(side,('side',))]: assert invoke(p,'start',*args)=='ready'
    db=plant.connect(main)
    db.execute('update plant set p=2,f=2')
    assert invoke(main,'replace',1,2)=='replaced'
    # First pulse and its separate coordinator commit: the process can exit
    # after the actuator commits but before recording a reply.
    script=Path(plant.__file__).with_name('coordinator.py')
    p=subprocess.run([sys.executable,'-B',str(script),str(journal),str(main),
         '0','1','1',str(int(lost)),'direct',str(int(crash))],capture_output=True)
    assert p.returncode==(73 if crash else 0)
    with open_db(journal) as log:
        assert log.execute('select count(*) from replies').fetchone()[0]==int(not crash)
    before=invoke(main,'observe')
    assert before==[1,1,2 if lost else 1,2]
    if notice=='local':
        assert invoke(main,'replace',2,grip)=='replaced'
        assert invoke(main,'observe')[:2]==[1,2] # ordinary observation still doesn't report scope
        # A concurrent writer with a different binding cannot serialize
        # between selecting a pulse and applying the selected generation.
        def cannot_interleave():
            w=sqlite3.connect(main,timeout=0)
            try:
                w.execute('update plant set gen=3,scope=?',(3-grip,))
                raise AssertionError('interleaved writer')
            except sqlite3.OperationalError as e:
                assert e.sqlite_errorcode==sqlite3.SQLITE_BUSY
            finally: w.close()
    else:
        # The source authority itself has not reached the writer. Same
        # old snapshot in both worlds; abort is not safety-by-assumption.
        assert invoke(main,'observe')==before
        cannot_interleave=None
    status,pulse=select_and_apply(db,cut,interleave=cannot_interleave)
    expected='unbound_source' if notice=='unreceived' else ('no_joint_policy' if lost or cut==3 else 'admitted')
    assert status==expected
    if pulse is None:
        at=invoke(main,'evaluate')
        assert [row[0] for row in at[1]]==[0]  # refusal did not consume a physical slot
        if notice=='unreceived': assert invoke(main,'replace',2,grip)=='replaced'
        assert invoke(main,'apply',1,2,0,0,'direct')!=['denied'] # cutoff actually elapses
    else:
        k,a,out,policy=pulse
        assert (k,a)==(2,-1 if grip==1 else 1)
        assert out[-1]==2 and select_and_apply(db,cut)==('stale_cut',None)
    # Unrelated effect progresses in every branch, even after refusal.
    assert invoke(side,'apply',0,0,1,0,'direct')==[0,0,-1,1]
    assert invoke(main,'replace',3,3)=='replaced'
    if pulse:
        # Read the next visible input after the actual widening. The table
        # is the bound controller's policy, not truth-indexed test code.
        prefix=()
        for slot in range(2,cut):
            t,k,mask=invoke(main,'lease')
            obs=invoke(main,'observe')
            assert (obs[:2],t,k)==([slot,3],slot,3)
            prefix += ((a,(t+1,tuple(obs[2:]),mask,True)),)
            a=policy[prefix]
            assert invoke(main,'apply',slot,k,a,0,'direct')!=['denied']
        t,k,mask=invoke(main,'lease')
        obs=invoke(main,'observe')
        prefix += ((a,(t+1,tuple(obs[2:]),mask,True)),)
        assert policy[prefix]=='done'
    else:
        for slot in range(2,cut):
            assert invoke(main,'apply',slot,3,0,0,'direct')!=['denied']
    truth,events=invoke(main,'evaluate')
    assert len(events)==cut and (truth[:2]==[0,0])==(pulse is not None)
    assert all(row[2]==0 for row in events[1:])==(pulse is None)
    return status

if __name__=='__main__':
    c=Counter()
    for grip,notice,lost,cut,crash in product((1,2),('local','unreceived'),(False,True),(3,4),(False,True)):
        with TemporaryDirectory() as tmp:
            c[run(Path(tmp),grip,notice,lost,cut,crash)]+=1
    assert c=={'admitted':4,'unbound_source':16,'no_joint_policy':12}
    print(dict(sorted(c.items())),'independent stops: 32; both main stops after crash: 2')
