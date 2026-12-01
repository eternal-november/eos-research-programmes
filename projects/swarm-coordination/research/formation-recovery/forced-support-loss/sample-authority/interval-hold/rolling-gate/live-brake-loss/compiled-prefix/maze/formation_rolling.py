"""Join live bridge authority to bounded acceleration, replayed in native Box2D."""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
from contextlib import ExitStack
from itertools import product
import formation_forced_support as f
from formation_sample_authority import role,SLOT,REPLAY,DEADLINE
import formation_interval_hold as source

T=source.READY
L,R=f.blackouts(f.HIDDEN)[0]
END=Q(8)
A=Q(8)
DT=Q(1,1024)
PHASE=1920
X,V=Q(361,256),Q(3,8)
XLOW=X
GO=Q(8693,1024)
EXIT= T+(R-X)+(1-V)**2/(2*A)
ROOT=Path(__file__).resolve().parents[1]
FROZEN_PREFIX=[]

def precommand(k,lim):
    return 0 if k<=387 else 8 if k<=515 else 0 if k<=1840 else -8

def state(lim):return X if lim==8 else XLOW

def independent(tape,run,lim):
    """Exact continuous solution for the actual per-tick force sequence."""
    x=v=Q(0)
    ideal={}
    for j,row in enumerate(tape):
        k,h,w=row.split()
        assert int(k)==j
        if j:
            if j<=PHASE:a=precommand(j,lim)
            elif j<=PHASE+int((1-V if run else V)/lim/DT):a=lim if run else -lim
            elif run and int(GO/DT)<j<=int(GO/DT)+128:a=-8
            else:a=0
            x+=v*DT+a*DT**2/2
            v+=a*DT
        # The original Step uses updated velocity. Confirm the relation
        # on every returned state, not just the endpoints of the maneuvers.
        assert Q(w)==v and abs(Q(h)-(x+v*DT/2))<Q(1,10**10),(j,h,w,x,v)
        assert 0<=v<=1
        ideal[j]=x
    assert ideal[PHASE]==state(lim)
    assert max(ideal[j] for j in range(PHASE+1))==state(lim)<L
    return ideal

def guard(end,measured_x,v,lim):
    common=T-state(lim)+(1-v)**2/(2*lim)
    return (end is not None and measured_x+v*v/(2*lim)<L
            and end>common+R and common+END+f.BYTE_DELAY<=DEADLINE)

def exact_guard(end,measured_x,v,lim):
    # Direct time until the velocity ramp ends plus time at unit speed.
    if end is None:return False
    t=(1-v)/lim
    progress=(1+v)*t/2
    brake_x=measured_x+v*(v/lim)/2
    return (brake_x<L and T+t+(R-state(lim)-progress)<end
            and T+t+(END-state(lim)-progress)+f.BYTE_DELAY<=DEADLINE)

def exercise(check,until,due,status,lim,retry=False,armed='launch-compatible-prefix'):
    with TemporaryDirectory() as storage,ExitStack() as stack:
        p=Path(storage)
        hc=stack.enter_context(ExitStack())
        H=hc.enter_context(role(p/'host','host'));S=stack.enter_context(role(p/'spare','spare'))
        J=stack.enter_context(role(p/'survey','surveyor'))
        r=f.Radio(5)
        stack.callback(r.close)
        def wire(t,u,v,msg,lost=False):
            if msg is None:return None
            y=r.send(str(float(t)),u,v,bytes.fromhex(msg),lost)[2]
            return y.hex() if y is not None else None
        sample=wire(Q(1,2),'Surface2','B','4402')
        ack=wire(SLOT,'B','Surface2',H('sample','Surface2',sample),retry)
        depart=SLOT
        if retry:
            assert not S('depart',str(SLOT),'B',ack)
            assert H('crash') is None
            hc.close()
            H=hc.enter_context(role(p/'host','host'))
            depart=REPLAY
            ack=wire(depart,'B','Surface2',H('replay-sample'))
        assert S('depart',str(depart),'B',ack)
        assert wire(Q(3,4),'Side','A','5a')=='5a'
        assert S('dock',str(depart+1))=='5202'
        valid_from=depart+1+f.BYTE_DELAY
        def qualify():
            record=S('lease',str(valid_from),str(until),str(due))
            got=wire(valid_from,'Surface2','P',('5201'+record[4:]) if record and status=='stale' else record,status=='lost')
            known=J('lease',str(valid_from),'Surface2',got)
            return record,Q(known) if known is not None else None
        record,end=qualify() if valid_from<=T else (None,None)
        with Popen([str(ROOT/'rolling'),'fast' if lim==8 else 'reduced'],stdin=PIPE,stdout=PIPE,text=True) as plant:
            print(armed,file=plant.stdin,flush=True)
            trace=list()
            while not (line:=plant.stdout.readline().strip()).startswith('cut '):
                assert line
                trace.append(line)
            known_force=Q(line.split()[1])
            assert known_force==lim
            if FROZEN_PREFIX:assert trace==FROZEN_PREFIX
            else:FROZEN_PREFIX.extend(trace)
            k,h,w=trace[-1].split()
            assert int(k)==PHASE and Q(w)==V and abs(Q(h)-(state(lim)+V*DT/2))<Q(1,10**10)
            positive=check(end,Q(h),Q(w),known_force)
            print('go' if positive else 'stop',file=plant.stdin,flush=True)
            plant.stdin.close()
            trace.extend(x.strip() for x in plant.stdout)
            assert plant.wait(timeout=4)==0
        xs=independent(trace,positive,lim)
        if valid_from>T:
            # Late evidence is actual, but cannot be used at the earlier
            # actuator decision. Even a different causal prefix cannot
            # meet the deadline from the actual late cut.
            record,later=qualify()
            assert not positive and later==until
            assert valid_from+8-L+f.BYTE_DELAY+1/(4*lim)>DEADLINE
        side=S('side',str(source.SHORT),str(due))
        sidecut=source.SHORT+source.SIDE
        if side is None:
            assert record is not None and until==source.LONG
            side=S('side',str(until),str(due))
            sidecut=until+source.SIDE
        assert wire(sidecut,'Surface2','A',side)=='5302' and sidecut<=due
        finish=None
        if positive:
            assert end==until and EXIT<end and xs[int(end/DT)]>R
            assert Q(trace[int(end/DT)].split()[1])>R
            assert max(i for i,x in xs.items() if x<END)==int(GO/DT)-1
            assert xs[int(GO/DT)]==END
            finish=GO+f.BYTE_DELAY
            assert xs[int(finish/DT)]==END+Q(1,16) and Q(trace[-1].split()[2])==0
            assert all(f.visibility(f.GOAL,f.at(f.START,f.GOAL,(END+Q(1,16))/END),f.HIDDEN))
            assert H('survey','P',wire(finish,'P','B','4d02'))
        else:
            assert max(xs.values())==state(lim)+V*V/(2*lim)<L
            assert max(Q(row.split()[1]) for row in trace)<L
        return finish,sidecut,H('audit'),S('audit'),J('audit'),tuple(r.tape)

if __name__=='__main__':
    f.plant_geometry()
    assert T+8-L+f.BYTE_DELAY==Q(487,56)
    assert Q(487,56)+Q(1,16)==Q(981,112)>DEADLINE
    assert Q(1,4)/(DEADLINE-Q(487,56))==Q(14,3)
    assert GO+f.BYTE_DELAY==Q(8949,1024)<DEADLINE
    # Old high-only first leg is vulnerable if braking power is cut.
    assert Q(45,32)+Q(1,2)**2/8>L
    assert X+V*V/8==Q(731,512)<L
    assert EXIT==Q(21939,7168)<source.LONG
    assert source.SHORT<EXIT<source.LONG
    pairs=good=0
    for u,d,m,lim in product((source.SHORT,source.LONG),(Q(49,16),Q(25,8)),
                          ('current','lost','stale'),(Q(4),Q(8))):
        x=exercise(guard,u,d,m,lim);y=exercise(exact_guard,u,d,m,lim)
        assert x==y and (x[0] is not None)==(lim==8 and u==source.LONG and d==Q(25,8) and m=='current')
        pairs+=1;good+=x[0] is not None
    for lim in (Q(4),Q(8)):
        args=(source.LONG,Q(25,8),'current',lim,True)
        x=exercise(guard,*args);y=exercise(exact_guard,*args)
        assert x==y and x[0] is None and x[1]==Q(25,8)
        pairs+=1
    print(pairs,good)
    print('shared native prefix before the actuator rate status is observed')
    print('bounded acceleration 4 cannot meet 35/4 under hidden readiness; native stop and lower bound 981/112')
    print('one native irreversible prefix: rated 4 stops before the shadow; rated 8 delivers at 8949/1024')
    print('restarted host replay at 21/32 really qualifies but is physically too late even at acceleration 8')
    print('exact continuous overlap through hold, previous sample and independent report still earned')
