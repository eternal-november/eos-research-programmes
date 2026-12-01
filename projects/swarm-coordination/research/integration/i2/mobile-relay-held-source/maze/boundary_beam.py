"""Qualify one swept boundary using a returned reference beam, not actuator pose."""
from non_atomic_release import Installed,Plant,shape,safe,seen_ray,PART,END,A,PORT,BASE,R,Q
from non_atomic_release import Radio,TemporaryDirectory,Path,sqlite3,export,Duty,Proof,Outcome,g
from world import xy,intersect,block
from itertools import product

BAND=Q(5,4)
MIN_TOP=BAND

def first_return(scene,offset,ref):
    u,v=xy(PORT),xy(A)
    start=(u[0],u[1]+offset);end=(v[0],v[1]+offset)
    hits=[(t,name) for name,box in scene if (t:=intersect(start,end,box)) is not None]
    t,name=min(hits,default=(None,None))
    if t is None:return "reference" if ref else "unreturned"
    return "panel" if name==shape(0)[0] else "external-obstruction"

class Emitter:
    def __init__(self,plant,width,drift,epoch,reference=True):
        self.plant=plant
        self.epoch=epoch;self.drift=drift;self.ref=reference
        self.limit=width
        plant.sql("""create table beam(cut int primary key, stamp int, aim text, result text)""")
        plant.sql("""create table calibration(stamp int primary key, d text)""")
    def calibrate(self,stamp):
        assert abs(self.drift)<=self.limit and self.limit>=0
        self.plant.sql("insert into calibration values(?,?)",(stamp,str(self.limit)))
    def observe(self,cut,force_nominal=False):
        # Only the simulated sensor supplier reads the actual actuator
        # position to construct a physical scene. It exports a return,
        # not that position or a yes/no collision result.
        stamp=self.plant.sql("select stamp,d from calibration order by stamp desc limit 1")
        nominal=R+(Q(stamp[0][1]) if stamp and not force_nominal else 0)
        actual_shift=nominal+self.drift
        off=Q(self.plant.sql("select tenth from position")[0][0],10)
        ret=first_return(BASE+(shape(off),),actual_shift,self.ref)
        self.plant.sql("insert into beam values(?,?,?,?)",(cut,self.epoch,str(nominal),ret))
        return ret

class BeamPort(Installed):
    def context(self,t):
        c=self.c
        # This version has no access to the actuator coordinate or the
        # source scene. Qualification is a theorem over the declared
        # full monotone shape/support class.
        pose=c.execute("select x,y from actor").fetchone()
        epoch,=c.execute("select epoch from authority").fetchone()
        lease=c.execute("select epoch from cross_grant").fetchone()
        samp=c.execute("select stamp,aim,result from beam where cut=?",(t,)).fetchone()
        side=c.execute("select result from diagnostic").fetchone()
        trusted=False
        if samp and pose==PORT and samp[2]=="reference":
            stamp,nominal,_=samp
            support=c.execute("select d from calibration where stamp=?",(stamp,)).fetchone()
            if support:
                d=Q(support[0])
                h=Q(nominal)
                trusted=d>=0 and h-d>=R and h+d<=MIN_TOP
        duty=Duty("old passage","qualified return",t)
        p=Proof(duty.subject,duty.kind,(epoch,samp,pose)) if trusted and lease==(epoch,) else None
        return export((epoch,pose,samp),duty,t,4,("observed",),
                      {"cross":{"observed":Outcome(t,True,3 if side==("G",) else None,p)}},
                      g["Row"],{"cross":("boundary-beam-v1",epoch)})

def direct(mode,width,drift,steps,deadline,retire):
    if mode in ("remount-unqualified","no-return") or retire or steps>=deadline:return ()
    assert mode!="stale-assume"
    # This direct comparator reads the same declared waveform and
    # calibration inequality, not the current actuator database.
    return (steps+1,) if (BAND+R+width+drift)<END else ()

def run(mode,width,drift,steps,deadline,retire):
    r=Radio(1)
    try:
        with TemporaryDirectory() as d:
            p=Plant(Path(d)/"rail.sqlite")
            assert p.move(1,PORT)=="moved"
            p.sql("insert into installed values(2)")
            assert r.send("2.04","B","Far",b"G")[2]==b"G"
            p.sql("insert into diagnostic values('G')")
            assert r.send("3.125","C","J",b"2")[2]==b"2"
            p.sql("insert into cross_grant values(2)")
            p.act(4,steps)
            lost=mode=="no-ack"
            assert r.send("4.25","C","J",b"K",lost)[2]==(None if lost else b"K")
            epoch=2 if mode.startswith("remount") else 1
            emitter=Emitter(p,width,drift,epoch,mode!="no-return")
            emitter.calibrate(1)
            if mode=="remount-qualified":emitter.calibrate(2)
            path=[]
            for k in range(5,deadline+1):
                if k==5 and retire:p.sql("update authority set epoch=3")
                ret=emitter.observe(k,mode=="stale-assume")
                if mode=="stale-assume":
                    # An intentionally unsound unqualified nominal ray
                    # replacement. The real movement guard still refuses.
                    assert k==5 and ret=="reference"
                    return p.move(k,A)
                if BeamPort(p).run(k)=="moved":
                    path.append(k);break
                p.act(k,steps)
            assert p.sql("select * from installed")==[(2,)]
            assert p.sql("select * from diagnostic")==[("G",)]
            return tuple(path)
    finally:r.close()

def theorem_check():
    # The source class is a rectangular upper panel with top still
    # above all declared sampled beams. Exact rational fixture tests.
    n=0
    for z in range(31):
        d=Q(z,100);nom=R+d
        assert nom+d<=MIN_TOP
        for xi in range(-z,z+1):
            drift=Q(xi,100)
            for i in range(9,23):
                offset=Q(i,10)
                obs=first_return(BASE+(shape(offset),),nom+drift,True)
                pred=Q(offset)-BAND>nom+drift
                assert (obs=="reference")==pred, (offset,drift,d,obs)
                if pred:assert safe(offset)
                n+=1
        end_ok=all(first_return(BASE+(shape(END),),nom+Q(y,100),True)=="reference" for y in range(-z,z+1))
        assert end_ok==(d<Q(23,100))
    # A small newly admitted protrusion inside the swept strip
    # defeats both ray samples. This is a deliberately unqualified
    # frame dependency, not a supported old-shape case.
    u,w=xy(PORT),xy(A)
    x=(u[0]+w[0])/2;y=u[1]+Q(17,100);eps=Q(3,100)
    out=BASE+(shape(END),("out-of-scope-short-tab",(x-eps,x+eps,y-eps,y+eps)),)
    assert first_return(out,Q(0),True)==first_return(out,R,True)=="reference"
    assert block(PORT,A,out,R)
    print(n,"exact shifted beams: guard-band safety holds; uniform completed recovery needs mount error below 23/100")

if __name__=="__main__":
    theorem_check()
    frames=(("standard",Q(0),Q(0)),("standard",Q(1,5),Q(-1,5)),
            ("standard",Q(1,5),Q(1,5)),("no-ack",Q(1,5),Q(1,5)),
            ("standard",Q(23,100),Q(23,100)),("remount-unqualified",Q(1,5),Q(-1,5)),
            ("remount-qualified",Q(1,5),Q(-1,5)),("no-return",Q(0),Q(0)))
    for (mode,d,x),steps,dl,rev in product(frames,(5,6),(6,7),(False,True)):
        r=run(mode,d,x,steps,dl,rev)
        t=direct(mode,d,x,steps,dl,rev)
        assert r==t,(mode,d,x,steps,dl,rev,r,t)
    assert run("stale-assume",Q(1,5),Q(-1,5),5,6,False)=="blocked"
    print("64 broker plus optic runs, one stale nominal ablation: same installed crossing consumes the actual qualified read")
