"""Declared fixed-window policy family; test native transport and actual movement."""
import replay
from itertools import product
from subprocess import run
from pathlib import Path

CUT=4  # radio microticks, before physical tick 16
EXP='a0g12'  # named actor a, generation 0, gate g, original action tick 12
COST={'compact':2,'full':6,'skip':0}
POLICIES=('skip','compact','full','unconditional_compact','unconditional_full')
# Archive and maintenance are separate named duties. Both share the Base
# receiver; Q sends both. P sends the occurrence evidence.
def events(cap,old,maint,setup,sched,block,mode):
    sends=[]
    def push(t,good,s,p):sends.append((t,int(good),s,p))
    if old: push(0,True,'Q','x'*old)
    encoding=sched.removeprefix('unconditional_')
    cue_len=COST[encoding]
    # Cold compact binding must itself be delivered; its pre-agreed contents
    # are keyed to this one slot and can't be inferred merely from the byte.
    held=old+maint+cue_len+(2 if setup=='cold' and encoding=='compact' else 0)
    choose=cue_len>0 and (held<=cap or sched.startswith('unconditional_'))
    # This diagnostic is optional. Honest source may emit a veto or a positive
    # occurrence. Status labels below generate wire events, never feed the
    # controller directly.
    cue_time=5 if mode=='late' else 2
    if choose:
        if encoding=='compact' and setup=='cold': push(1,True,'P','tt')
        tag='1' if mode=='retired' else '0'
        value='v' if block else 'm'
        raw=tag+value if encoding=='compact' else EXP.replace('0',tag)+value
        push(cue_time,mode!='lost','Q' if mode=='wrong_source' else 'P',raw)
    push(3, True, 'Q', 'd'*maint)
    return sorted(sends,key=lambda row:row[0]), choose

def controller(obs, setup):
    bound=setup=='warm'
    for time,returned in obs:
        if time>CUT or returned=='-':continue
        who,raw=returned.split(':',1)
        if who!='P': continue
        if raw=='tt' and time==1:
            bound=True
        elif time==2 and (raw==EXP+'v' or (bound and raw=='0v')):
            return 16
    return 17

def reference(sends,cap):
    tx={}; rx=0; output=[]
    for t,good,who,p in sends:
        available=tx.get(who,0)+len(p)<=cap
        if available:tx[who]=tx.get(who,0)+len(p)
        after=available and good and rx+len(p)<=cap
        if after:rx+=len(p)
        output.append((t,who+':'+p if after else '-'))
    return output

def evaluate(cap, old, maint, setup, policy, block, mode, obs):
    att=controller(obs,setup)
    old_done=(not old) or (0,'Q:'+'x'*old) in obs
    maint_done=(3,'Q:'+'d'*maint) in obs
    archive_ok=old_done and maint_done
    assert replay.worker(block,att) # actual common-clock native plant effects
    return (archive_ok,att==16)

def main():
    jobs=[]
    for cap,old,maint,warm in product(range(3,13),range(0,5),range(1,5),('warm','cold')):
        if old+maint>cap:continue # no method can meet both at these fixed slots
        for policy,block,mode in product(POLICIES,(False,True),('good','lost','late','retired','wrong_source')):
            cfg=(cap,old,maint,warm,policy,block,mode)
            sends,choose=events(*cfg)
            jobs.append((cfg,sends,choose))
    data=''.join(f'{cfg[0]} {len(sends)} '+' '.join(' '.join(map(str,e)) for e in sends)+'\n'
                 for cfg,sends,_ in jobs)
    exe=Path(__file__).with_name('transport').resolve()
    rows=run([str(exe)],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
    assert len(rows)==len(jobs)
    active={}; detail={}
    for (cfg,sends,choose),row in zip(jobs,rows):
        cap,old,maint,warm,policy,block,mode=cfg
        obs=list(zip((j[0] for j in sends),row.split()))
        assert obs==reference(sends,cap)
        archive,early=evaluate(*cfg,obs)
        active[cfg]=(archive,early)
        detail[cfg]=(choose,obs)
    cases=0; warmgain=0; coldgain=0; harmful=0; costnotfree=0; early_total=0
    for cfg,res in active.items():
        cap,old,maint,setup,policy,block,mode=cfg
        if policy!='compact':continue
        assert res[0]
        assert not res[1] or (block and mode=='good')
        by={p:active[cap,old,maint,setup,p,block,mode] for p in POLICIES}
        # Strong direct exhaustive comparison over implementable schedules
        # that preserve both duties in every declared wire/outcome variant.
        admissible=[]
        for p in POLICIES:
            if all(active[cap,old,maint,setup,p,b,m][0] for b,m in
                   product((False,True),('good','lost','late','retired','wrong_source'))):
                admissible.append(p)
        assert res[1]==max(by[p][1] for p in admissible)
        warmgain+=(setup=='warm' and res[1] and not by['full'][1])
        coldgain+=(setup=='cold' and res[1] and not by['full'][1])
        harmful+=not by['unconditional_compact'][0]
        if setup=='warm' and res[1] and not active[cap,old,maint,'cold','compact',block,mode][1]:
            costnotfree+=1
        early_total+=res[1]; cases+=1
    sample=(6,2,2,'warm','compact',True,'good')
    assert active[sample]==(True,True)
    assert active[(6,2,2,'cold','compact',True,'good')]==(True,False)
    assert active[(9,2,2,'warm','full',True,'good')]==(True,False)
    assert active[(10,2,2,'warm','full',True,'good')]==(True,True)
    print('native broker runs:',len(jobs))
    print('robust qualified compact cases:',cases,'early:',early_total)
    print('warm/cold gains over frozen full-format comparator:',warmgain,coldgain)
    print('omitting setup would overstate early service in:',costnotfree)
    print('unprotected compact would lose mandatory delivery in:',harmful)
    print('native transport, full-ledger accounting, and strongest admissible fixed-window schedule agree')
if __name__=='__main__':main()
