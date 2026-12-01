"""After an actual survey, test reporting and physical egress separately."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
import json,sys
from itertools import product
from run_contact import joined,local,H,permits,disposition,physical_send
from exit_plan import NAME,MAIN,A,Z,visible,select
from survey_world import edge,block,panel,walls,R as RADIUS

ROOT=Path(__file__).parent
FRAME='59070c010201'

def exit_phase(mode,forward,return_panel,reached,may,deadline,arm):
    def callback(r,cuts,root,outward_path):
        report=disposition(mode,forward)(r,cuts,root)
        current=reached is True
        denial=(('P','J','57','94'),) if reached is False else ()
        msg='56070c010201' if reached=='old' else FRAME
        token=physical_send(r,'58','P','J',msg,denial)
        assert bool(token)==(reached is not False)
        raw=['P','J',token] if token else None
        # Separate current physical configuration begins after survey motion.
        bodies=walls+((panel(return_panel),) if return_panel is not None else ())
        if return_panel is not None:
            # The very path just executed is no longer clear in the new
            # world. This assessor assertion is never available to the actor.
            assert any(block(u,v,bodies,RADIUS) for u,v in zip(outward_path,outward_path[1:]))
        def checked(raw):
            nodes=tuple(map(tuple,raw))
            for u,v in zip(nodes,nodes[1:]):
                assert current or edge(u,v)!=MAIN
                assert not block(u,v,bodies,RADIUS)
            return nodes
        elapsed=None
        with Popen([sys.executable,'-I',str(ROOT/'exit_actor.py')],
                   stdin=PIPE,stdout=PIPE,text=True) as child:
            def ask(message):
                print(json.dumps(message),file=child.stdin,flush=True)
                answer=child.stdout.readline()
                assert answer
                return json.loads(answer)
            action,*args=ask([raw,may,deadline,arm])
            end=Z
            if action=='inspect':
                pre=checked(args[0])
                assert pre[0]==Z
                place=pre[-1]
                site=tuple(map(tuple,args[1]))
                assert place in site
                elapsed=len(pre) # moves plus the paid physical ray
                action,*args=ask(visible(place,site,return_panel))
                assert action=='move'
                tail=checked(args[0])
                assert tail[0]==place
                end=tail[-1]
                elapsed+=len(tail)-1
            elif action=='move':
                p=checked(args[0])
                assert p[0]==Z
                end=p[-1]
                elapsed=len(p)-1
            else:assert action=='hold' and args==[None]
            child.stdin.close();assert child.wait(timeout=4)==0;child.stdout.close()
        if elapsed is not None:
            assert end==A and elapsed<=deadline
            assert physical_send(r,58+elapsed,'J','Side','59',())=='59'
        else:assert end==Z
        # Neither raw receipt/custody nor arrival at the survey pose
        # is used as evidence of reaching the egress location.
        return report,elapsed
    return callback

def main():
    static=select('checked')
    assert (static[0] if static else None)=={'braid-kr':32,'braid-rb':33,'tree':None}[NAME]
    # Actual first principal test keeps a changed panel across stages;
    # the installed exit program uses only the new paid observation.
    if NAME=='tree':
        cases=[(False,None,None,r,m,D) for r,m,D in product((False,True),(False,True),(32,33))]
    else:
        cases=[(True,H[1 if j==2 else 2],H[j],r,m,D)
               for j,r,m,D in product((1,2),(False,True),(False,True),(32,33))]
    # An actual delivered old outbound offer is not valid reverse permission.
    cases.append(cases[0][:3]+('old',False,32))
    reports=exited=full=0
    for i,(outloss,h0,h1,ret,may,deadline) in enumerate(cases):
        mode=('normal','outbound-cut','both-cut','direct-cut')[i%4]
        with TemporaryDirectory() as d:
            x=[]
            for arm in ('checked','direct'):
                root=Path(d)/arm;root.mkdir()
                x.append(joined.first.trial(root,True,False,'success','separate',arm,
                        local(root,h0,outloss,True,permits,
                              exit_phase(mode,True,h1,ret,may,deadline,arm))))
        assert x[0]==x[1] and x[0][0]==(True,True)
        report,actual=x[0][-1][2]
        exp='delivered' if mode in ('normal','direct-cut') else 'custodied' if mode=='outbound-cut' else 'outstanding'
        assert report==exp
        assert (actual is not None)==((ret is True) or bool(may and static and static[0]<=deadline))
        if ret is True:assert actual==1
        reports+=report=='delivered';exited+=actual is not None
        full+=report=='delivered' and actual is not None
    print(NAME,len(cases),reports,exited,full,static[0] if static else None,flush=True)
if __name__=='__main__':main()
