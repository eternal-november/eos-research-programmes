"""A captured boundary beam must persist through the actual x-overlap window."""
from boundary_beam import first_return,MIN_TOP,Q,shape,BASE,R,A,PORT
from non_atomic_release import Plant,Installed,END,Radio,TemporaryDirectory,Path,sqlite3,export,Duty,Outcome,Proof,g
from world import xy,intersect
from itertools import product

START,FINISH=xy(PORT),xy(A)
_,BOX=shape(END)
SPAN=START[0]-FINISH[0]
ENTER=(START[0]-BOX[1]-R)/SPAN
EXIT=(START[0]-BOX[0]+R)/SPAN
assert (ENTER,EXIT)==(Q(91,250),Q(159,250))
CAPTURE=Q(5)

def oracle(delay,down):
    # Exact continuous collision of the known trajectory with the
    # actually moving panel. A time-varying y translation becomes
    # a straight relative line in the panel's stationary captured frame.
    start=(START[0],START[1]+down*delay)
    end=(FINISH[0],FINISH[1]+down*(delay+1))
    return intersect(start,end,BOX,R) is None

def cap_beam(d,v,delay,kind):
    protect=delay+EXIT if kind=="window" else delay+1 if kind=="whole" else Q(0)
    return R+d+v*protect

class TimedPort(Installed):
    def __init__(self,p,kind,physical,delay):
        super().__init__(p);self.kind=kind
        self.actual=physical # execution-side only
        self.delay=delay
    def context(self,t):
        c=self.c
        pose=c.execute("select x,y from actor").fetchone()
        epoch,=c.execute("select epoch from authority").fetchone()
        raw=c.execute("select stamp,aim,value from optic").fetchone()
        mdl=c.execute("select d,v,generation,valid_until from bounds").fetchone()
        auth=c.execute("select epoch from cross_grant").fetchone()
        side=c.execute("select result from diagnostic").fetchone()
        duty=Duty("live-crossing","aged boundary support",t+1)
        proof=None
        if raw and mdl and auth==(epoch,) and pose==PORT and side==("G",):
            stamp,h,ref=raw;d,v,gen,valid=mdl
            stamp,h,d,v,valid=map(Q,(stamp,h,d,v,valid))
            age=t-stamp
            horizon=EXIT if self.kind=="window" else 1
            if gen==epoch and 0<=age and t+horizon<=valid and h-d>=R+v*(age+horizon) and h+d<=MIN_TOP and ref=="reference":
                proof=Proof(duty.subject,duty.kind,(epoch,stamp,h,d,v,EXIT))
        return export((epoch,raw,mdl),duty,t,4,("complete-support",),
                      {"cross":{"complete-support":Outcome(t+1,True,3 if side==("G",) else None,proof)}},
                      g["Row"],{"cross":("timed window",epoch,self.kind)})
    def execute(self,ctx,action,t):
        assert self.c.in_transaction and action=="cross"
        assert oracle(self.delay,self.actual) # proof checked against actual independent actuator tape
        self.c.execute("update actor set x=?,y=?",A)
        self.c.execute("insert into turns values(?,?)",(str(t),str(t+1)))
        return "moved"

def direct(d,v,drift,delay,kind,grant,arrived,expiry):
    # Same observation scope and deadline, no trace-state oracle.
    h=cap_beam(d,v,delay,kind)
    return arrived and grant and h+d<=MIN_TOP and h+drift<Q(3,4) and CAPTURE+delay+(EXIT if kind=="window" else 1)<=expiry

def run(d,v,drift,down,delay,kind,grant,arrived,expiry=Q(8)):
    r=Radio(1)
    try:
        with TemporaryDirectory() as tmp:
            p=Plant(Path(tmp)/"actuator.sqlite")
            assert p.move(1,PORT)=="moved"
            p.sql("insert into installed values(2)")
            assert r.send("2.04","B","Far",b"G")[2]==b"G"
            p.sql("insert into diagnostic values('G')")
            assert r.send("3.125","C","J",b"2")[2]==b"2"
            p.sql("insert into cross_grant values(2)")
            p.act(4,5);p.act(5,5)
            assert p.sql("select * from stage")==[(4,14),(5,20)]
            p.sql("create table optic(stamp text,aim text,value text)")
            p.sql("create table bounds(d text,v text,generation int,valid_until text)")
            p.sql("create table turns(start text,end text)")
            p.sql("insert into bounds values(?,?,2,?)",(str(d),str(v),str(expiry)))
            if not grant:p.sql("update authority set epoch=3")
            h=cap_beam(d,v,delay,kind)
            if arrived:
                # This is a returned local observation, not a yes/no
                # sweep evaluator. Motion rate and timing are scoped separately.
                p.sql("insert into optic values(?,?,?)",(str(CAPTURE),str(h),first_return(BASE+(shape(END),),h+drift,True)))
            if kind=="snapshot":
                data=p.sql("select value from optic")
                return bool(data and data[0][0]=="reference"),oracle(delay,down)
            chose=TimedPort(p,kind,down,delay).run(CAPTURE+delay)
            yes=chose=="moved"
            assert p.sql("select * from installed")==[(2,)]
            assert p.sql("select * from diagnostic")==[("G",)]
            assert bool(p.sql("select * from turns"))==yes
            assert yes==direct(d,v,drift,delay,kind,grant,arrived,expiry)
            return yes
    finally:r.close()

def main():
    total=0
    for v,last,delay,kind,grant,arrived in product((Q(6,25),Q(3,5)),(-1,1),(Q(1,4),Q(1,2)),("window","whole"),(True,False),(True,False)):
        d=Q(1,10)
        for down in (Q(0),v):
            run(d,v,d*last,down,delay,kind,grant,arrived);total+=1
    d=Q(1,10);q=Q(1,4)
    for drift in (-d,d):
        assert run(d,Q(6,25),drift,Q(6,25),q,"window",True,True)
    assert not run(d,Q(6,25),d,Q(6,25),q,"whole",True,True)
    assert run(d,Q(3,5),d,Q(3,5),q,"snapshot",True,True)==(True,False)
    assert run(d,Q(6,25),d,Q(6,25),q,"window",True,True,Q(6))
    assert not run(d,Q(6,25),d,Q(6,25),q,"window",True,True,Q(23,4))
    assert Q(3,4)-Q(3,5)*q>R  # source is genuinely open at movement start
    print(total,"timed beam replays: derived x-overlap beats a whole-leg exclusion at matched rate and mount")
    print("the same clear snapshot can precede a real mid-leg collision; authority still required")
if __name__=="__main__":main()
