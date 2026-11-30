from pathlib import Path
from subprocess import run,check_output
from sys import path
from itertools import product
from collections import Counter
from contextlib import nullcontext
from activation_check import transport
from dataclasses import dataclass

R=Path(__file__).resolve().parent
path.insert(0,str(R/'radio'))
from release import Source,Residual,use
path.insert(0,str(R/'radio/crossing'))
from check import plant,step,pos,N,T

def states(kind):
    w=plant(); robot,blocker=w.agents
    robot.x,robot.y,robot.dir=1,1,N.Direction.RIGHT
    blocker.x,blocker.y,blocker.dir=(3 if kind=='near' else 4),1,N.Direction.LEFT
    w._recalc_grid()
    p0=robot.x; wall=blocker.x
    step(w,a=T.FORWARD)
    p1=robot.x
    assert (p0,p1)==(1,2)
    early_clear=blocker.x!=3
    if kind=='reoccupied':
        step(w,b=T.FORWARD)
        assert pos(blocker)==(3,1) and early_clear
    now_clear=blocker.x!=3
    shift=int(kind=='near')
    # Use exactly the original Nav2 method extraction and declared
    # two-sample TF provider, changing only the experiment driver.
    return (w,early_clear,now_clear,(p0,p1,wall,shift),w._cur_steps)

@dataclass(frozen=True)
class Observed:
    subject:str
    cut:int
    view:bool

def main():
    variants=('far','near','reoccupied')
    inputs=[states(k)[3] for k in variants]
    data=''.join(' '.join(map(str,p))+'\n' for p in inputs)
    raw=check_output(['python3','-B',str(R/'nav/replay.py'),str(R/'nav')],input=data,text=True)
    points=tuple(map(float,raw.split()))
    assert points==(2.,2.,2.)
    # Both consumers have the same projected observable whether running
    # the calculation independently or sharing its value.
    naive={k:v>1 for k,v in zip(variants,points)}
    c=Counter()
    for kind,cap,cert,contact,version in product(variants,(4,5),('fresh','old','none'),
                                               (False,True),(False,True)):
        w,early,actual,_,cut=states(kind)
        if naive[kind] and not actual:
            control=states(kind)[0]
            step(control,a=T.FORWARD)
            assert pos(control.agents[0])==(2,1) # native suppresses block
        packet=None
        if cert!='none':
            value=actual if cert=='fresh' else early
            # Old snapshot is taken before a possible actor move. Do not
            # mint a new timestamp for the old 'clear' value.
            packet=Observed('cell-3-1' if version else 'cell-elsewhere',
                            cut if cert=='fresh' else cut-1,value)
        sent='-' if packet is None else str(int(packet.view))
        side,got,rx,tx=transport(cap,contact,False,True,(sent,'-','-'))
        assert side and rx<=cap
        qualified=(packet is not None and got!='-' and packet.subject=='cell-3-1' and packet.cut==cut)
        if qualified:
            assert bool(int(got))==actual
            rows=(Residual((got,),cut if bool(int(got)) else None),)
        else:
            rows=(Residual(('could be clear',),cut),Residual(('could be occupied',),None))
        def commit():
            step(w,a=T.FORWARD)
            assert pos(w.agents[0])==(3,1)
            return True
        go,a,_=use(Source(('cell-3-1','native'),rows,cut,True,nullcontext,commit,lambda:False),cut)
        assert go==(qualified and actual)
        c['crossed' if go else 'withheld']+=1
        c['side report kept']+=1
    assert c=={'withheld':71,'crossed':1,'side report kept':72}
    print(dict(sorted(c.items())))
    print('Common projected range: 2 in all three physical histories.')
if __name__=='__main__':main()
