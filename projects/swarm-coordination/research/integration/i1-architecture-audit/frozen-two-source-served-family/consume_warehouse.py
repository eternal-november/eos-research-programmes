"""Persistent native warehouse trace with a source-owned local inspection."""
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
import ast, hashlib, json, sqlite3

from route import INIT, State, World, authorized, bind, pose, readout, T, N, plant

R = Path(__file__).resolve().parent
SOURCE = R / "radio/crossing/source/native_source.py"
b = SOURCE.read_bytes()
assert hashlib.sha1(f"blob {len(b)}".encode()+bytes([0])+b).hexdigest() == "9797bf36970d5eb14fef7a150fab7562c450dff6"
tree = ast.parse(b)
obs, = [d for c in tree.body if isinstance(c,ast.ClassDef) and c.name=="Warehouse"
        for d in c.body if isinstance(d,ast.FunctionDef) and d.name=="_get_default_obs"]
g = {**N.step.__globals__}
exec(compile(ast.Module(body=[obs],type_ignores=[]),str(SOURCE),"exec"),g)

def make(marked):
    w=plant()
    N.Agent.counter=N.Shelf.counter=0
    w.agents=[N.Agent(x,y,N.Direction[d],0) for x,y,d in INIT]
    w.n_agents=len(w.agents)
    w.shelfs=[N.Shelf(x,y) for y in (1,3) for x in (1,3)]
    w.request_queue=list(w.shelfs) if marked else []
    w.sensor_range=1
    w._obs_sensor_locations=9
    w.fast_obs=False
    w.normalised_coordinates=False
    # All action returns contain local observations. Only read at the approved
    # sensing cuts; a simulation evaluator may see state but the policy may not.
    w._make_obs=lambda a:g["_get_default_obs"](w,a)
    w._recalc_grid()
    return w

def move(w,i,a):
    actuators=[T.NOOP.value]*w.n_agents
    actuators[i]=T[a].value
    return N.step(w,actuators)[0][0]

def x_of(o):
    return tuple(int(x) for x in o["self"]["location"])

def sensors(o):
    return list(o["sensors"])

def operate(writer,hardware,worlds,w,cap,local,force):
    k,_=bind(cap,local)
    belief=frozenset(State(1,x) for x in worlds)
    choose=k.make("local","qualified")
    # Independent direct search uses the identical declared view and costs.
    assert choose(belief)==k.direct(belief,"qualified","local")
    if not choose(belief):
        return "not guaranteed"
    actual=hardware
    seen="-";side=False
    for cut in range(1,6 if local else 5):
        assert choose(belief)==k.direct(belief,"qualified","local")
        a=force if cut==1 and force else choose(belief)[0]
        assert a in choose(belief)
        o=move(actual,0,a if a!="inspect" else "NOOP")
        if a=="inspect":
            # The non-rotated dictionary sensor places world-east at index 5.
            # This consumes a turn of the native source before the read is used.
            seen=str(int(not bool(sensors(o)[5]["has_agent"][0])))
        if cut==2:
            y=x_of(o)[1]
            if w.fault!="none":
                i={("left",1):2,("right",1):3,("left",3):4,("right",3):5}[w.fault,y]
                o=move(actual,i,"FORWARD")
            # Different trusted relay supplier; its view is not a local
            # observation until the native callback supplies the bit.
            seen,side=readout.__wrapped__(cap,pose(actual),w.link)
            set_face(writer,(authorized(pose(actual)),y),5 if local else 4)
        selfview=(*x_of(o),N.Direction(o["self"]["direction"]).name)
        belief=next(b for b in k.advance(belief,a,"qualified","local")
                    if k.view(next(iter(b)),"local")==(selfview,seen))
        if choose(belief)==("done",):
            assert side
            return o, cut, x_of(o), authorized(pose(actual))
    raise AssertionError("terminal not reached")

def connect(writer):
    d=sqlite3.connect(writer,isolation_level=None)
    d.execute("pragma synchronous=full")
    d.execute("create table if not exists duty(name primary key,face text,deadline int)")
    d.execute("create table if not exists result(name primary key,face text,observed int,value int)")
    return d

def set_face(writer,face,deadline):
    with closing(connect(writer)) as d:
        d.execute("insert or replace into duty values(?,?,?)",
                  ("inspection-old",json.dumps(face),deadline))

def settle(writer, observation, observed, applied):
    # The fixture owner qualifies both the local capture and live authority.
    # No external change can move the plant inside one terminal operation.
    with closing(connect(writer)) as d:
        d.execute("begin immediate")
        scope=d.execute("select face,deadline from duty where name='inspection-old'").fetchone()
        face=json.dumps(x_of(observation))
        middle=sensors(observation)[4]
        if not scope or scope[0]!=face or observed!=applied or applied>scope[1] or middle["has_shelf"] != [1]:
            d.rollback()
            return None
        v=int(middle["shelf_requested"][0])
        d.execute("insert or ignore into result values(?,?,?,?)",
                  ("inspection-old",face,observed,v))
        result=d.execute("select face,observed,value from result where name='inspection-old'").fetchone()
        d.commit()
        return result

def main():
    worlds=tuple(World(x) for x in ("none","left","right"))
    wide=worlds+(World("left",False),World("right",False))
    good=0
    for src,cap,local,force in ((worlds,5,False,None),(wide,4,True,"RIGHT")):
        for w in src:
            for marked in (False,True):
                with TemporaryDirectory() as d:
                    warehouse=make(marked)
                    writer=Path(d)/'inspection.db'
                    o,cut,face,authorized_x=operate(writer,warehouse,src,w,cap,local,force)
                    assert cut==(5 if local else 4)
                    assert face[0]==authorized_x
                    target=(authorized_x,face[1])
                    assert settle(writer,o,cut,cut+1) is None
                    set_face(writer,(4-authorized_x,face[1]),cut)
                    assert settle(writer,o,cut,cut) is None
                    with closing(connect(writer)) as ledger:
                        assert ledger.execute("select count(*) from result").fetchone()==(0,)
                    set_face(writer,target,cut)
                    result=settle(writer,o,cut,cut)
                    native_shelf=next(s for s in warehouse.shelfs if (s.x,s.y)==target)
                    scored=int(native_shelf in warehouse.request_queue)
                    assert result==(json.dumps(target),cut,scored) and scored==int(marked)
                    assert settle(writer,o,cut,cut)==result
                    good+=1
    for family,cap in ((worlds,4),(wide,5)):
        assert operate(None,make(True),family,family[0],cap,False,None)=="not guaranteed"
    assert good==16
    print("16 local inspections settled by their deadline from native shelf observations.")
    print("Wrong-face and late observations never settle. Blind four-cut guarantee rejected.")

if __name__=="__main__":main()
