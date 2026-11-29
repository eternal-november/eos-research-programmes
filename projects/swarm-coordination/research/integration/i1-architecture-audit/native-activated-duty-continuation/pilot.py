from pathlib import Path
from types import SimpleNamespace as NS, ModuleType
from functools import lru_cache
from dataclasses import dataclass
import hashlib, builtins, ast, numpy as np
import isolated as iso
root=Path(__file__).parent
n=iso.load_native(root/"native_source.py")
# Exact native non-fast public shelf/agent observation implementation.
g=dict(np=np,_LAYER_AGENTS=0,_LAYER_SHELFS=1)
syntax=iso.read(root/"native_source.py")
exec(compile(ast.Module(body=iso.funcs(syntax,["_make_obs","_get_default_obs"]),
                        type_ignores=[]),str(root/"native_source.py"),"exec"),g)
def pin(file,blob):
    b=(root/file).read_bytes()
    assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==blob
    return compile(b,str(root/file),"exec")
S=pin("search.py","20daa25ce5d8f12ec2da350e6186096fbd85eb1a")
C=pin("controller.py","51af78257f4c5ea51910db4ee9f8e74fcbe5e158")
# Execute the unchanged frontier operation from the checked #1105 source.
delta_file=root/"source_frontier_base.py"
pin(delta_file.name,"b00637ac84e403cb0adee44ee55a4487731bb6e5")
tree=ast.parse(delta_file.read_bytes())
decl,=[x for x in tree.body if isinstance(x,ast.ClassDef) and x.name=="Delta"]
lib=dict(dataclass=dataclass)
exec(compile(ast.Module(body=[decl],type_ignores=[]),str(delta_file),"exec"),lib)
Delta=lib["Delta"]
class Board:
    def __init__(self, draw, sensor_x=2, use_delta=True):
        n.Agent.counter=n.Shelf.counter=0
        self.y=(1,3,6,8)
        loc=[(3,y,n.Direction.RIGHT) for y in self.y]+[(4,2,n.Direction.DOWN),(4,5,n.Direction.DOWN),(sensor_x,4,n.Direction.RIGHT)]
        w=NS(grid_size=(11,11),msg_bits=0,n_agents=7,
             agents=[n.Agent(x,y,d,0) for x,y,d in loc],
             grid=np.zeros((2,11,11),dtype=int),goals=[(4,y) for y in self.y],
             highways=np.zeros((11,11),dtype=bool),
             shelfs=[n.Shelf(x,y) for x,y in [(3,i) for i in self.y]+[(9,8),(9,9)]],
             reward_type=n.RewardType.GLOBAL,_cur_steps=0,_cur_inactive_steps=0,
             max_steps=30,max_inactivity_steps=None,
             image_obs=False,image_dict_obs=False,fast_obs=False,
             normalised_coordinates=False,sensor_range=2,_obs_sensor_locations=25,
             _get_info=lambda:{})
        w.request_queue=[w.shelfs[0],w.shelfs[3]]
        self.use_delta=use_delta
        self.gen=[0,0]
        self.initial_frontier=frozenset([(0,0,1),(1,0,4)])
        self.frontier=self.initial_frontier
        self.composed=Delta(frozenset(),frozenset())
        w._recalc_grid=lambda:n._recalc_grid(w)
        w._is_highway=lambda x,y:n._is_highway(w,x,y)
        w._make_obs=lambda a:g["_make_obs"](w,a)
        w._get_default_obs=lambda a:g["_get_default_obs"](w,a)
        self.w=w
        self.draws=iter([draw,5,6])
        self.before=[]
        self.paid=[]
        w.np_random=self
        w._recalc_grid()
        for j in range(4):
            self.go([j],n.Action.TOGGLE_LOAD)
        assert self.queue()==(1,4) and self.w._cur_steps==4
    def choice(self,candidates):
        k=next(self.draws)
        s,=[v for v in candidates if k==v.id]
        self.before.append(self.queue())
        return s
    def queue(self):return tuple(s.id for s in self.w.request_queue)
    def local(self):
        return self.w._make_obs(self.w.agents[-1])
    def cue(self):
        local=self.local()
        x,y=local["self"]["location"]
        choices=[]
        for shelf,target_y in ((2,3),(3,6)):
            i,j=3-int(x)+2,target_y-int(y)+2
            if 0<=i<5 and 0<=j<5:
                item=local["sensors"][5*j+i]
                if item["has_shelf"]==[1] and item["shelf_requested"]==[1]:
                    choices.append(shelf)
        # These are fixed lane labels before delivery, not shelf ids
        # reported by the sensor.
        assert len(choices)<=1
        return choices[0] if choices else "-"
    def go(self,agents,action=n.Action.FORWARD):
        self.before=[]
        m=[n.Action.NOOP.value]*len(self.w.agents)
        for j in agents:m[j]=action.value
        _,reward,_,_,_=n.step(self.w,m)
        pre=self.before
        assert len(pre)==int(reward[0])
        for v,u in zip(pre,[*pre[1:],self.queue()]):
            k,=[i for i,(a,b) in enumerate(zip(v,u)) if a!=b]
            a=(k,self.gen[k],v[k])
            self.gen[k]+=1
            b=(k,self.gen[k],u[k])
            assert a in self.frontier and b not in self.frontier
            if self.use_delta:
                self.composed=self.composed.then(Delta(frozenset({a}),frozenset({b})))
                self.frontier=self.composed.act(self.initial_frontier)
            else:
                # Independent ordinary per-occurrence ledger, no delta operation.
                self.frontier=(self.frontier-{a})|{b}
            self.paid.append(v[k])
        assert sorted(k[2] for k in self.frontier)==sorted(self.queue())
    def stage(self,phase,action):
        if phase in (2,3) and action!="wait":
            if not self.permitted(action):
                # The denied invocation consumes the scheduled cut.
                # Independent work at the final cut still runs.
                self.go([3] if phase==3 else [])
                return False
        if phase==1:
            self.go([0] if action=="old" else [])
            # Environment fault changes which clearance role is current.
            # Actual blocker effect is a genuine native motion at the
            # selected lane, not a hidden service-complete oracle.
            new=self.queue()[0]
            self.go([new+2] if new in (2,3) else [])
        elif phase==2:
            self.go([4] if action=="clear-b" else [5] if action=="clear-c" else [])
        else:
            self.go([3,1] if action=="deliver-b" else [3,2] if action=="deliver-c" else [3])
        return True
    def permitted(self,command):
        key,=[s for slot,gen,s in self.frontier if slot==0]
        return {2:"b",3:"c"}.get(key)==command[-1]
def prefix(draw,word,sensor_x=2):
    board=Board(draw,sensor_x)
    for t,m in enumerate(word,1):
        board.stage(t,m)
    return board
MENU={1:("old","wait"),2:("clear-b","clear-c","wait"),
      3:("deliver-b","deliver-c","wait")}
@dataclass(frozen=True)
class Node:
    draw:int
    word:tuple
    phase:int
    work:int
    stopped:bool=False

def initial():
    return frozenset(Node(d,(),1,0) for d in (2,3))
def make_view(node,mode):
    if node.phase not in (2,3):return node.phase,"-"
    return node.phase,prefix(node.draw,node.word,0 if mode=="masked" else 2).cue()
@lru_cache(None)
def transitions(o,a,grade):
    assert a in MENU[o.phase]
    w=(*o.word,a)
    past=prefix(o.draw,o.word)
    # Match the real source gate before modeling the operation.
    if o.phase in (2,3) and a!="wait" and not past.permitted(a):return ()
    b=prefix(o.draw,w)
    done=(set(b.paid)=={1,o.draw,4} and len(b.paid)==3 and b.w._cur_steps<=8)
    return (Node(o.draw,w,o.phase+1,7 if done else 0),)
def menu(t):
    return MENU[t]
def module(key,src,hook,val):
    m=ModuleType(key)
    orig=builtins.__import__
    def imp(name,*x,**kw): return val if name==hook else orig(name,*x,**kw)
    m.__dict__["__builtins__"]=dict(vars(builtins),__import__=imp)
    exec(src,m.__dict__)
    return m
api=ModuleType("native_model")
api.CUT=3;api.transitions=transitions;api.menu=menu;api.view=make_view
search=module("frozen_search",S,"native",api)
control=module("frozen_controller",C,"search",search)
def oracle(cell,mode):
    if all(x.work==7 for x in cell):return ("done",)
    s=next(iter(cell))
    if s.phase>3:return ()
    winners=[]
    for m in menu(s.phase):
        sets=[transitions(x,m,"declared") for x in cell]
        if any(not z for z in sets):continue
        vals=set(sum(sets,()))
        if all(oracle(frozenset(x for x in vals if make_view(x,mode)==obs),mode) for obs in
               {make_view(v,mode) for v in vals}):
            winners.append(m)
    return tuple(winners)
def execute(which,draw):
    board=Board(draw,use_delta=which=="frozen")
    choose=control.selector("qualified","declared",3)
    cell=initial()
    word=[]
    for phase in range(1,4):
        due=board.cue() if phase>1 else "-"
        cell=frozenset(x for x in cell if make_view(x,"qualified")== (phase,due))
        assert cell
        ref=oracle(cell,"qualified")
        decision=choose(cell) if which=="frozen" else ref[0]
        assert decision in ref
        word.append(decision)
        assert board.stage(phase,decision)
        assert 1 in board.paid
        cell=frozenset(y for x in cell for y in transitions(x,decision,"declared"))
    assert board.paid==[1,draw,4] and board.w._cur_steps==8
    assert board.queue()==(5,6)
    return word,board.paid,board.queue(),board.frontier
for choice in (2,3):
    x=execute("frozen",choice)
    assert x==execute("direct",choice)
    print("source replacement",choice,"commands",x[0],"physical paid",x[1],"owed",x[2])
for p in [("old",),("old","wait")]:
    a=prefix(2,p,0)
    b=prefix(3,p,0)
    # The far observer cannot even distinguish with its complete raw
    # public native dict, not just after projecting request bits.
    import json
    enc=lambda x:json.dumps(x,sort_keys=True,default=lambda o:o.tolist() if hasattr(o,"tolist") else int(o))
    assert enc(a.local())==enc(b.local()) and a.cue()==b.cue()=="-"
    assert [prefix(c,p,2).cue() for c in (2,3)]==[2,3]
assert control.selector("masked","declared",3)(initial()) is None
assert not oracle(initial(),"masked")
# Direct containment continues old and unaffected duties. It does not
# authorize a new target on the unresolved shared local view.
for choice in (2,3):
    b=prefix(choice,("old","wait","wait"),0)
    assert b.paid==[1,4] and b.queue()[0]==choice
# A stale wrong-lane request reaches the actual source gate and is
# refused without accidentally paying that target or erasing side work.
for choice in (2,3):
    b=prefix(choice,("old","wait"))
    target="deliver-c" if choice==2 else "deliver-b"
    pos=[(z.x,z.y) for z in b.w.agents]
    assert not b.stage(3,target)
    assert b.paid==[1,4] and b.queue()[0]==choice
    assert all((b.w.agents[i].x,b.w.agents[i].y)==pos[i] for i in (1,2))
print("exact earlier duty-frontier composition and ordinary per-occurrence update agree on the live residual ledger.")
print("native public local observation distinguishes both named lanes at the permitted sensor placement, while full raw readings match outside that support.")
print("fixed 8-tick bound: exact frozen and ordinary contingent policies tie in both positive histories. With no qualified cue, both preserve old/side effects but cannot guarantee the triggered delivery.")
