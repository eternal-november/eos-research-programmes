"""Simulators, observations and coordinator failures on one logical schedule."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess
import sys
import json
import coordinator as c
from compare import checked,direct,prefix,CAP

HERE=Path(__file__).resolve().parent
MODES=('fresh','lost','retired','transported')
SCOPES=range(4)

def issue(p,log,slot,gen,a,e,arm,crash):
    out=subprocess.run([sys.executable,'-B',str(HERE/'coordinator.py'),
                        *map(str,(log,p,slot,gen,a,int(e),arm,int(crash)))],
                        capture_output=True,text=True)
    assert out.returncode==(73 if crash else 0),(out.stdout,out.stderr)
    return None if crash else json.loads(out.stdout)

def test(root,e,mode,scope,late,blind_arm,finish_crash):
    p=root/'plant';log=root/'journal';side=root/'side-plant'
    assert c.plant(p,'start')=='ready'
    assert c.plant(side,'start','side')=='ready'
    first=issue(p,log,0,0,1,e==0,'core',True)
    assert first is None
    # The next command is an existing independently issued old duty.
    second=issue(p,log,1,0,-1,e==1,'core',True)
    assert second is None
    d=c.open_db(log)
    assert d.execute('select * from replies').fetchall()==[]
    oldrows=d.execute('select * from sent order by slot').fetchall()
    d.close()
    old_obs=c.plant(p,'observe')
    assert old_obs[:2]==[2,0]
    assert old_obs[2:]==list(prefix(e)[2][:2])
    # Authoritative fresh lease, installed independently from coordinator DB.
    assert c.plant(p,'replace',1,scope)=='replaced'
    side_effect=c.plant(side,'apply',0,0,1,0,'core')
    assert side_effect[:2]==[0,0]
    initial=c.plant(p,'lease')
    if mode=='fresh':
        observation=c.plant(p,'observe')
        assert observation[:2]==initial[:2]
    elif mode=='transported':
        # An old sample must be explicitly exported under a matching slot
        # and no intervening actuation. The simulation scope authorizes it.
        assert old_obs[0]==initial[0]
        observation=[old_obs[0],initial[1],*old_obs[2:]]
    elif mode=='retired':
        observation=old_obs
    else:observation=None
    use=observation[2] if observation and observation[:2]==initial[:2] else None
    actions=checked(use,initial[2]) if blind_arm=='core' else direct(use,initial[2])
    assert actions==direct(use,scope)
    denied=False
    if late:
        # Radio-side read can precede another authority transfer. Its
        # physical speed statement is stable at the same source slot, but
        # a former grant cannot be consumed after the second change.
        assert c.plant(p,'replace',2,scope & 1)=='replaced'
        denied=(c.plant(p,'apply',2,1,actions[0],0,blind_arm)==['denied']) if actions else False
        assert denied==bool(actions)
        now=c.plant(p,'lease')
        # The same slot with no intervening step permits reusing the
        # qualified physical fact, not the grant.
        assert now[:2]==[2,2]
        actions=checked(use,now[2]) if blind_arm=='core' else direct(use,now[2])
        assert actions==direct(use,scope&1)
    else:now=initial
    if actions:
        result=issue(p,log,2,now[1],actions[0],False,blind_arm,finish_crash)
        if not finish_crash:
            assert result[:2]==[0,0]
        else:
            assert result is None
        # Work completion receipt from a supervisor may attest terminal
        # speeds. It does not recreate a lost exact outcome of slot 0/1.
        terminal=c.plant(p,'observe')
        assert terminal==[3,now[1],0,0]
        # A re-sent pulse cannot repeat the effect at a spent slot.
        assert c.plant(p,'apply',2,now[1],actions[0],0,blind_arm)==['denied']
    truth,logp=c.plant(p,'evaluate')
    if actions:
        assert truth[0:2]==[0,0] and truth[3]==3 and abs(truth[2])<=CAP
        assert sum(row[0]==2 for row in logp)==1
    else:
        assert truth[3]==2 and all(row[0]!=2 for row in logp)
    rows=c.open_db(log).execute('select * from replies').fetchall()
    assert len(rows)==int(bool(actions) and not finish_crash)
    return oldrows,truth,logp,denied,actions,side_effect

def main():
    t=Counter()
    for e,mode,scope,late,finish_crash in product((-1,0,1),MODES,SCOPES,(False,True),(False,True)):
        with TemporaryDirectory() as tmp:
            root=Path(tmp)
            left=root/'core';right=root/'direct'
            left.mkdir();right.mkdir()
            core=test(left,e,mode,scope,late,'core',finish_crash)
            base=test(right,e,mode,scope,late,'direct',finish_crash)
            assert core==base
            assert core[0]==[(0,0,1),(1,0,-1)]
            t['worlds']+=1;t['stale-grant refusals']+=core[3]
            t['guaranteed-policy completions']+=bool(core[4])
            t['completions with lost controller reply']+=bool(core[4]) and finish_crash
    # Identical old request histories can require opposite actions. The two
    # source histories can be safe after repair, while still not allowing
    # exact reconstruction of an old pulse from terminal speeds.
    with TemporaryDirectory() as tmp:
        root=Path(tmp);a=root/'a';b=root/'b';a.mkdir();b.mkdir()
        x=test(a,0,'fresh',3,False,'core',True)
        y=test(b,1,'fresh',3,False,'core',True)
        assert x[0]==y[0] and x[1][:2]==y[1][:2]==[0,0]
        assert x[4]==(1,) and y[4]==(-1,)
        assert x[2][0][3]!=y[2][0][3]
        # Stronger projection collision: retain the full coordinator
        # journal and the speed bit used for the final command.
        u=root/'u';u.mkdir()
        z=test(u,-1,'fresh',3,False,'core',True)
        assert y[4]==z[4]==(-1,) and y[1][:4]==[0,0,4,3] # gap differs; not exported
        assert y[1][:2]==z[1][:2]==[0,0]
        dy=c.open_db(b/'journal');dz=c.open_db(u/'journal')
        for table in ('sent','replies'):
            assert dy.execute(f'select * from {table} order by slot').fetchall()==dz.execute(f'select * from {table} order by slot').fetchall()
        assert prefix(1)[2][0]==prefix(-1)[2][0]==0
        assert y[2][1][3]!=z[2][1][3]
    print(json.dumps(t,sort_keys=True))
if __name__=='__main__':main()
