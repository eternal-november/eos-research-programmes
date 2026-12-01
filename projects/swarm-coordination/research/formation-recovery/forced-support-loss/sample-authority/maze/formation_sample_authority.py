"""Native ACK-separated role execution on the forced-loss geometry."""
from contextlib import ExitStack,contextmanager
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
import json,sys
import formation_forced_support as f

SOURCE=Path(__file__).with_name('support_owner.py').resolve()
SLOT=Q(5,8)
WIDER=Q(7,8)
REPLAY=Q(21,32)
REPLAY_LATE=Q(11,16)
EARLY=Q(5,4)
FARTHER=Q(11,8)
RETRY_GATE=Q(45,32)
DEADLINE=Q(35,4)
UNRELATED=Q(25,32)

@contextmanager
def role(folder,k):
    folder.mkdir(exist_ok=True)
    with Popen([sys.executable,'-I',str(SOURCE),k],stdin=PIPE,stdout=PIPE,text=True,cwd=folder) as p:
        crashed=False
        def ask(*a):
            nonlocal crashed
            print(json.dumps(a),file=p.stdin,flush=True)
            line=p.stdout.readline()
            if a==('crash',):
                assert not line
                crashed=True
                return None
            return json.loads(line)
        try:yield ask
        finally:
            p.stdin.close()
            assert p.wait(timeout=4)==(81 if crashed else 0)

def direct(ready,gate,deadline):
    if ready is None:return None
    # Independent finite event-time enumeration: safe to leave only at a
    # cut with the confirmation, then a unit-per-time remaining leg.
    for t in sorted({gate,ready}):
        if t>=gate and t>=ready and t+f.length(f.route(4))-gate+f.BYTE_DELAY<=deadline:return t
    return None

def checked(ready,gate,deadline):
    if ready is None:return None
    t=max(gate,ready)
    return t if 8+(t-gate)+f.BYTE_DELAY<=deadline else None

def execute(check,gate,mode,crash,held,deadline):
    # Actual crash is visible only to the assessor, not to local owners.
    with TemporaryDirectory() as d,ExitStack() as ctx:
        root=Path(d)
        host_ctx=ctx.enter_context(ExitStack())
        host=host_ctx.enter_context(role(root/'host','host'))
        spare=ctx.enter_context(role(root/'spare','spare'))
        survey=ctx.enter_context(role(root/'surveyor','surveyor'))
        radio=f.Radio(5)
        ctx.callback(radio.close)
        def wire(t,u,v,msg,lost=False):
            if msg is None:return None
            data=radio.send(str(float(t)),u,v,bytes.fromhex(msg),lost)[2]
            return data.hex() if data is not None else None
        sample=wire(Q(1,2),'Surface2','B','4402',mode=='sample-lost')
        ack=host('sample','Surface2',sample)
        ack_cut=WIDER if mode=='late' else SLOT
        retry=mode in ('retry','retry-late')
        answer=wire(ack_cut,'B','Surface2','4101' if mode=='stale' and ack else ack,
                    mode=='ack-lost' or retry)
        move=spare('depart',str(ack_cut),'B',answer)
        if retry:
            assert not move
            assert host('crash') is None
            host_ctx.close()
            host=host_ctx.enter_context(role(root/'host','host'))
            ack_cut=REPLAY if mode=='retry' else REPLAY_LATE
            answer=wire(ack_cut,'B','Surface2',host('replay-sample'))
            move=spare('depart',str(ack_cut),'B',answer)
        assert wire(UNRELATED if ack_cut<WIDER else Q(29,32),'Side','A','5a')=='5a'
        ready=None
        if move:
            assert not spare('dock',str(ack_cut+Q(7,8)))
            cert=spare('dock',str(ack_cut+1))
            assert cert=='5202'
            cut=ack_cut+1+f.BYTE_DELAY
            received=wire(cut,'Surface2','P',cert,mode=='ready-lost')
            if survey('ready',str(cut),'Surface2',received):ready=cut
        assert not spare('depart',str(3),'B',answer)
        depart=gate if held else check(ready,gate,deadline)
        old=f.GATE
        try:
            f.GATE=gate
            code='kept-short' if held else 'gated-short' if depart is not None else 'pending'
            assert f.continuous(code,f.PLANNED_BREAK if held else crash,depart or gate,ready)
            assert f.independent(code,f.PLANNED_BREAK if held else crash,depart or gate,ready)
        finally:f.GATE=old
        total=None
        if depart is not None:
            total=Q(8)+depart-gate+f.BYTE_DELAY
            assert total<=deadline
            assert host('survey','P',wire(total,'P','B','4d02'))
        h,x,y=host('audit'),spare('audit'),survey('audit')
        sample_settled=['sample','4402'] in h[0]
        assert sample_settled==(mode!='sample-lost')
        assert bool(x[1])==bool(move)
        assert bool(y[1])==(ready is not None)
        assert (['survey','4d02'] in h[0])==(total is not None)
        return sample_settled,ready,total,h,x,y,radio.tape

def main():
    f.plant_geometry()
    assert EARLY<FARTHER<RETRY_GATE<f.blackouts(f.HIDDEN)[0][0]
    assert SLOT+1+f.BYTE_DELAY==Q(15,8)
    assert 8+Q(15,8)-EARLY+f.BYTE_DELAY==Q(71,8)>DEADLINE
    assert 8+Q(15,8)-FARTHER+f.BYTE_DELAY==DEADLINE
    lower=f.blackouts(f.HIDDEN)[0][0]
    bound=DEADLINE-(1+f.BYTE_DELAY+8-lower+f.BYTE_DELAY)
    assert REPLAY<bound==Q(19,28)<REPLAY_LATE
    assert 8+REPLAY+1+f.BYTE_DELAY-RETRY_GATE+f.BYTE_DELAY==DEADLINE
    n=sample=survey=0
    for g,c,m in product((EARLY,FARTHER,RETRY_GATE),(Q(3,2),Q(2),Q(18,7)),
                  ('current','late','stale','ack-lost','sample-lost','ready-lost','retry','retry-late')):
        one=execute(checked,g,m,c,False,DEADLINE)
        two=execute(direct,g,m,c,False,DEADLINE)
        assert one==two,(g,c,m)
        assert (one[2] is not None)==((g!=EARLY and m=='current') or (g==RETRY_GATE and m=='retry'))
        n+=1;sample+=one[0];survey+=one[2] is not None
    print(n,sample,survey)
    print('an actually settled old sample can remain unknown to the spare; only current received authority enables the move')
    print('verified ready at 15/8: fixed gate 5/4 misses 35/4, earlier travel to safe gate 11/8 meets it')
    print('ACK replay from the restarted host at 21/32 needs safe gate 45/32; 11/16 is too late even with arbitrary stopping')
    print('no sample or acknowledgement, stale evidence, late credit, and missing confirmation do not certify the short route')
    print('all separate diagnostic deliveries are preserved; matched independent timing reference ties')
if __name__=='__main__':main()
