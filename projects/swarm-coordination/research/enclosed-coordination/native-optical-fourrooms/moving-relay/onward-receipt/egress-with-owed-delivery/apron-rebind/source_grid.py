"""Exact AST bodies from source; no Gym, pygame or rendered images are claimed."""
import ast
from enum import IntEnum
from pathlib import Path
import numpy as np
from functools import lru_cache
SRC=Path(__file__).resolve().parent/"upstream"
_G={"np":np,"__name__":"pinned_source"}

def load(file):
    return ast.parse((SRC/file).read_text(),filename=str(SRC/file))

def install(body):
    node=ast.Module(body,[])
    exec(compile(ast.fix_missing_locations(node),"pinned-original","exec"),_G)

def defs(file,name,selected):
    c=next(x for x in load(file).body if isinstance(x,ast.ClassDef) and x.name==name)
    body=[x for x in c.body if isinstance(x,ast.FunctionDef) and x.name in selected]
    assert set(selected)=={x.name for x in body}
    return body

future=load("grid.py").body[0]
install([future]+[n for n in load("constants.py").body if isinstance(n,(ast.Assign,ast.AnnAssign))])
for n in ("WorldObj","Wall","Door","Goal","Floor"):
    x=next(x for x in load("world_object.py").body if isinstance(x,ast.ClassDef) and x.name==n)
    install([future,x])
grid=ast.ClassDef("Grid",[],[],defs("grid.py","Grid",("__init__","get","set","horz_wall","vert_wall","rotate_left","slice","encode","process_vis")),[])
install([future,grid])
env=ast.ClassDef("Environment",[],[],defs("minigrid_env.py","MiniGridEnv",
            ("_rand_int","put_obj","dir_vec","right_vec","front_pos","get_view_coords","get_view_exts","gen_obs_grid","gen_obs","step"))+
            defs("fourrooms.py","FourRoomsEnv",("_gen_grid",)),[])
install([future,env])
Grid,Environment,Door,Floor=(_G[x] for x in ("Grid","Environment","Door","Floor"))
OBJECT=_G["OBJECT_TO_IDX"];COLOR=_G["COLOR_TO_IDX"]
# source step receives enum with the standard three movement values; remaining
# enum values exist to satisfy comparisons, none are used by the planner.
class Actions(IntEnum):
    left=0;right=1;forward=2;pickup=3;drop=4;toggle=5;done=6

HOME=(2,2);TARGET=(6,2);RELAY=(6,6)

def late_change(e):
    # Actual source grid mutation at received inspection/custody, while the
    # delivery is still owed. Detour is on the other side of the room loop.
    for y in range(1,4):
        obj=e.grid.get(4,y)
        if isinstance(obj,Door):
            obj.is_open=True;obj.is_locked=False
    for x in range(5,8):
        if e.grid.get(x,4) is None:
            e.grid.set(x,4,Door("red",is_open=False,is_locked=True))

def fresh(seed,blocked,after=False):
    e=Environment();e._agent_default_pos=HOME;e._goal_default_pos=TARGET
    e.np_random=np.random.default_rng(seed);e._gen_grid(9,9)
    # None is the source generator's open aperture; overlay a real native Door.
    for y in range(1,4):
        if e.grid.get(4,y) is None:
            e.grid.set(4,y,Door("yellow",is_open=not blocked,is_locked=blocked))
    if after:late_change(e)
    e.grid.set(*RELAY,Floor("purple"))
    e.grid.set(*HOME,Floor("blue"))
    # An independent inspection contract consumes the cell encounter,
    # not the original single-agent environment's terminal reward.
    e.grid.set(*TARGET,Floor("green"))
    e.actions=Actions;e.agent_view_size=5;e.agent_dir=0;e.carrying=None
    e.see_through_walls=False;e.step_count=0;e.max_steps=10**8;e.render_mode=None
    e.mission="Inspect green, deliver the exact report, return home"
    return e

def observe(e):
    p=tuple(map(int,e.agent_pos));a=e.gen_obs()["image"]
    return (*p,int(e.agent_dir),bytes(a).hex())

def links(e,blocked):
    # Declared experimental optical line-of-sight rule, not native SubT RF:
    # the receiver's marker must be present in the actual processed view.
    coords=RELAY if blocked else HOME
    color="purple" if blocked else "blue"
    if tuple(e.agent_pos)==coords:return True
    vx,vy=e.get_view_coords(*coords)
    if min(vx,vy)<0 or max(vx,vy)>=e.agent_view_size:return False
    source=e.gen_obs()["image"]
    return tuple(map(int,source[vx,vy]))==(OBJECT["floor"],COLOR[color],0)

@lru_cache(None)
def cached(seed,blocked,after):
    return fresh(seed,blocked,after)

@lru_cache(None)
def observe_at(world,x,y,a):
    e=cached(*world);e.agent_pos=(x,y);e.agent_dir=a
    return observe(e)

@lru_cache(None)
def contact_at(world,x,y,a):
    e=cached(*world);e.agent_pos=(x,y);e.agent_dir=a
    return links(e,world[1])

@lru_cache(None)
def move_at(world,x,y,a,action):
    e=cached(*world);e.agent_pos=(x,y);e.agent_dir=a;e.step(Actions(action))
    return (*map(int,e.agent_pos),int(e.agent_dir))

BHOME=RELAY
CYCLE=(2,0,0,2,2,0,0,2)
BPERIOD=len(CYCLE)

@lru_cache(None)
def relay_pose(seed,right,clock):
    e=fresh(seed,True);e.agent_pos=BHOME;e.agent_dir=0 if right else 2
    for a in CYCLE[:clock%BPERIOD]:e.step(Actions(a))
    return (*map(int,e.agent_pos),int(e.agent_dir))

def relay_display(e,p):
    # Camera marker is the actual other actor's position at this cut.  It
    # affects the local field, not the separate authored exclusion guard.
    prior=e.grid.get(*p[:2])
    e.grid.set(*p[:2],Floor("purple"))
    result=observe(e)
    e.grid.set(*p[:2],prior)
    return result

def seen_relay(e,p):
    if tuple(e.agent_pos)==p[:2]:return False # occupancy forbids colocation
    prior=e.grid.get(*p[:2]);e.grid.set(*p[:2],Floor("purple"))
    vx,vy=e.get_view_coords(*p[:2])
    ok=(min(vx,vy)>=0 and max(vx,vy)<e.agent_view_size and
        tuple(map(int,e.gen_obs()["image"][vx,vy]))==(OBJECT["floor"],COLOR["purple"],0))
    e.grid.set(*p[:2],prior)
    return ok

@lru_cache(None)
def camera_and_contact(world,x,y,a,clock,right):
    e=cached(*world);e.agent_pos=(x,y);e.agent_dir=a
    e.grid.set(*RELAY,None) # remove the earlier fixture's stationary marker
    p=relay_pose(world[0],right,clock)
    return relay_display(e,p),seen_relay(e,p)

@lru_cache(None)
def reverse_at(world,x,y,a,clock,right):
    e=cached(*world)
    b=relay_pose(world[0],right,clock)
    e.agent_pos=b[:2];e.agent_dir=b[2]
    prior=e.grid.get(x,y)
    e.grid.set(x,y,Floor("red"))
    vx,vy=e.get_view_coords(x,y)
    result=(min(vx,vy)>=0 and max(vx,vy)<e.agent_view_size and
            tuple(map(int,e.gen_obs()["image"][vx,vy]))==(OBJECT["floor"],COLOR["red"],0))
    e.grid.set(x,y,prior)
    return bool(result)
