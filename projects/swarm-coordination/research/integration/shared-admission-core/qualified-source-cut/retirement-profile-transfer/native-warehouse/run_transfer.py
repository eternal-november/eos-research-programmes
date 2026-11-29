"""Native physical-source substitution for the frozen #950 consumer."""
import ast,hashlib
from pathlib import Path
from functools import lru_cache
from itertools import product
from subprocess import check_output
from dataclasses import dataclass
import isolated
HERE=Path(__file__).resolve().parent
GATE=(2,1)
TICKS=(24,25)

def id_git(p):
    data=p.read_bytes()
    return hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()

parent=HERE/'parent.py'
assert id_git(parent)=='de0c1d6091fb0924b62f180542083e44b847ab19'
tree=ast.parse(parent.read_text())
names={'Export','consumer','source_direct','samples'}
selected=[n for n in tree.body if getattr(n,'name',None) in names]
assert {n.name for n in selected}==names and len(selected)==4
g={'dataclass':dataclass,'TICKS':TICKS}
exec(compile(ast.Module(body=selected,type_ignores=[]),str(parent),'exec'),g)
Export,consumer,source_direct=[g[k] for k in ('Export','consumer','source_direct')]
n=isolated.load_native(HERE/'native_source.py')
A=n.Action

def pos(a):return a.x,a.y
def step(w,old=A.NOOP,new=A.NOOP):
    assert not(old==A.FORWARD and new==A.FORWARD)
    n.step(w,[old.value,new.value])
def blocked(w):
    x,y=GATE
    # Read the native occupancy layer, not a controller-side phase marker.
    body=bool(w.grid[0,y,x])
    assert body==(pos(w.agents[0])==GATE)
    return body

def legal(w,a,i,hold):
    if a==A.FORWARD:
        q=w.agents[0]
        temp=q.req_action
        q.req_action=a
        dest=q.req_location(w.grid_size)
        q.req_action=temp
        return not(i<hold and dest==GATE)
    return True
def guard_step(w,a,i,hold):
    granted=legal(w,a,i,hold)
    step(w,a if granted else A.NOOP)
    return granted
def cut_state(move,hold,i):
    w=isolated.make(n,False)
    w.shelfs=[];w.goals=[];w.request_queue=[]
    w._recalc_grid()
    step(w,A.FORWARD)
    if move!='leave':step(w,A.FORWARD)
    if move=='reenter':
        step(w,A.LEFT);step(w,A.LEFT)
    if i>0:
        if move in ('leave','reenter'):guard_step(w,A.FORWARD,0,hold)
        else:step(w)
    return w
def choices(move):
    # Admitted tail generator: previous instruction may run or not.
    return [A.NOOP,A.FORWARD] if move in ('leave','reenter') else [A.NOOP]

@lru_cache(None)
def gate_source(move,hold,i):
    w=cut_state(move,hold,i)
    q=w.agents[0]
    if blocked(w):return False
    # Reachability bound from current direction and allowed old operations,
    # acquired at the cut, not inferred from the realized next old action.
    for a in choices(move):
        if legal(w,a,i,hold) and a==A.FORWARD:
            temp=q.req_action
            q.req_action=a
            dest=q.req_location(w.grid_size)
            q.req_action=temp
            if dest==GATE:return False
    return True

@lru_cache(None)
def gate_direct(move,hold,i):
    # Execute every guard-allowed old branch from a fresh native prefix.
    # Query interval includes both old endpoints, then successor step.
    valid=[]
    for a in choices(move):
        w=cut_state(move,hold,i)
        pre=blocked(w)
        guard_step(w,a,i,hold)
        post=blocked(w)
        clear=not(pre or post)
        if clear:
            step(w,new=A.FORWARD)
            assert pos(w.agents[1])==GATE
        valid.append(clear)
    return all(valid)

@lru_cache(None)
def radio(age,t):
    data=check_output([HERE/'charge',str(age),str(t)],text=True).split()
    return bool(int(data[1]))

W=list(product(('hist0','hist1'),(7,9),('stay','leave','reenter'),(0,1,2),(7,8),range(4)))
presented=set();target=set()
for q,who,move,hold,age,mode in W:
    witness=tuple(gate_source(move,hold,i) for i in range(2))
    direct=tuple(gate_direct(move,hold,i) for i in range(2))
    assert witness==direct
    wire=tuple(radio(age,t) for t in TICKS)
    r=consumer(Export(q,who,'F-7',24,witness,wire))
    t=consumer(source_direct(q,who,move,hold,age,mode))
    presented.add(r);target.add(t)
    assert r==t, (move,hold,age,mode,witness,r,t)
assert presented==target and len(presented)==16
fixed={h:tuple(gate_source('reenter',h,i) for i in (0,1)) for h in (0,1,2)}
assert fixed=={0:(False,False),1:(True,False),2:(True,True)}
assert tuple(gate_source('leave',0,i) for i in (0,1))==(False,True)
w=cut_state('reenter',2,0);original=w.agents[0].dir
assert guard_step(w,A.RIGHT,0,2) and w.agents[0].dir!=original
print(len(W),'mapped witnesses and',len(presented),'attained classes for the unchanged #950 consumer')
print('native guard rejects the re-entry target but leaves a separate turn enabled')
print('the same clear observation admits now and refuses later when its applied hold expires')
