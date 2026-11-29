from itertools import permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
from handshake import Consumer, Support,token
from coordinator import plant as invoke
from catalogue import Catalogue, Context
from native import State

def run(path, order, grip, crash, cancellation, delay):
    a,b=map(path.joinpath,('support.db','consumer.db'))
    support=Support(a)
    support.install()
    assert invoke(b,'start')=='ready'
    c=Consumer(b)
    c.install()
    c.db.execute('update plant set p=2,f=2')
    assert invoke(b,'replace',1,2)=='replaced'
    assert invoke(b,'apply',0,1,1,0,'direct')==[1,2,1,1]
    assert invoke(b,'replace',2,grip)=='replaced'
    offer=support.offer()
    c.receive(offer)
    old_observation=c.status()
    assert old_observation==('live',None)
    assert support.accept_terminal((token,*old_observation))=='no_proof'
    terminal=None
    committed=False
    for ev in order:
        if ev=='rebind':
            result=support.request_rebind()
            assert (result=='rebound')==(terminal is not None)
        elif ev=='effect':
            proc=subprocess.run([sys.executable,'-B',str(Path(__file__).with_name('worker.py')),
                    str(b),'crash' if crash else 'normal'],capture_output=True,text=True)
            assert proc.returncode in (0,73),proc.stderr
            r='admitted' if proc.returncode==73 else json.loads(proc.stdout)
            if r=='admitted':
                assert proc.returncode==(73 if crash else 0)
                assert support.state()[:2]==(8,1) # offline oracle; not input to consumer
                committed=True
            else: assert r=='closed' and cancellation
        else:
            assert ev=='report'
            message=c.terminal(allow_cancel=cancellation)
            assert support.accept_terminal(None)=='no_proof'
            assert support.accept_terminal((('wrong-duty',token[1],token[2]),'closed',None))=='no_proof'
            assert support.accept_terminal(((token[0],token[1],token[2]-1),'closed',None))=='no_proof'
            if message is not None and not delay:
                terminal=message
                assert support.accept_terminal(message)=='released'
            else:
                assert support.state()[1]==1
        support.other_effect()
    final=c.terminal()
    assert final is not None
    if terminal is None:
        # A late fresh read recovers the terminal answer without repeating effect.
        assert support.state()[:3]==(8,1,1)
        assert support.accept_terminal(final)=='released'
    assert support.state()==(9,0,1 if ('rebind' in order[:order.index('report')] or terminal is None) else 0,3)
    assert support.accept_terminal(final)=='already_rebound'
    c.receive(offer) # a duplicated offer cannot reopen a terminal consumer
    assert c.consume()==('committed' if committed else 'closed')
    truth,rows=invoke(b,'evaluate')
    assert len(rows)==1+committed
    if committed: assert rows[1]==[1,2,-1 if grip==1 else 1,0]
    else: assert final[1:] == ('closed',None)
    if committed:
        # The support dependency ends at the already durable pulse; the
        # remaining admitted suffix does not depend on A's old binding.
        assert invoke(b,'replace',3,3)=='replaced'
        planner=Catalogue(Context('pinned-964','timely','declared',4))
        for cut in (3,4):
            # The actuator, not the coordinator or oracle, owns this state.
            p,f,g,slot,epoch,scope=Consumer(b).db.execute('select * from plant').fetchone()
            assert (slot,epoch,scope)==(cut-1,3,3)
            choice=planner.first({State(cut,(p,f,g),grip,False,True)})
            assert choice
            assert invoke(b,'apply',slot,epoch,choice[0],0,'direct')!=['denied']
        assert invoke(b,'observe')==[4,3,0,0]
    return (committed,terminal is None)

def main():
    counts=Counter()
    # Terminal messages are either delivered after the action or requested
    # before it, where 'open' cannot certify durable closure.
    for order,grip,crash,cancel,delay in product(permutations(('rebind','effect','report')),
                                              (1,2),(False,True),(False,True),(False,True)):
        with TemporaryDirectory() as path:
            ok,late=run(Path(path),order,grip,crash,cancel,delay)
            counts['prefix committed' if ok else 'cancel fenced']+=1
            counts['late proof' if late else 'early proof']+=1
            counts['independent progress']+=1
    assert counts=={'prefix committed':72,'cancel fenced':24,'early proof':36,
                    'late proof':60,'independent progress':96},counts
    print(dict(sorted(counts.items())))
if __name__=='__main__':main()
