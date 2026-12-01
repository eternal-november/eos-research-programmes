"""Two source ports, one persist-before-qualification receiver, actual exit."""
from contextlib import ExitStack
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
import sys
root=Path(__file__).resolve().parent
sys.path[:0]=[str(root/'radio_case'),str(root/'physical_case/maze')]
from durable_cut import Cut
from incremental import Event,START,AUTH
from replay import produce
from formation_causal_lease import (F,i,role,SLOT,DEADLINE,BASE,OWNED,A,B,PROOF,OLD_ASK,
                                    end_at,through)

def radio(mode,phase,e,heads,change,renew,path,prior):
    with TemporaryDirectory() as tmp,ExitStack() as stack:
        rec=Cut(Path(tmp)/'inbox',START,AUTH,mode);stack.callback(rec.close)
        # These receipts were actually acquired in the predecessor fixture.
        rec.offer([e[2],e[1]])
        r=stack.enter_context(Popen([str(root/'radio_case/radio/revalidate'),'5',change,
            'current',renew,'later','early-slot','pull',prior,path],stdin=PIPE,stdout=PIPE,text=True))
        def get():return r.stdout.readline().split()
        def put(x):print(x,file=r.stdin,flush=True)
        raw1,tx1=get();parent1=int(get()[0])
        assert raw1=='F' and not parent1
        rec.offer(value=raw1,phase=phase)
        put('-')
        work1,held1,at1=map(int,get());assert (work1,held1,at1)==(0,0,0)
        raw2,tx2=get();parent2=int(get()[0]);out=int(get()[0])
        if raw2 in 'abcFJR' and raw2!='-':rec.offer([e[0]] if parent2 else [],raw2)
        now,closed,proof=rec.snapshot()
        need=proof is not None and ['A',1] not in closed and out+5<=5
        put('?' if need else '-')
        wire_parent,asked,ask_tx,reply_tx=map(int,get())
        if asked and wire_parent:now,closed,proof=rec.offer([e[0]])
        version={'a':'F','b':'J','c':'R'}.get(proof,proof)
        put(version if version and all([o,n] in closed for o,n in heads.items()) else '-')
        work2,held2,at2=map(int,get())
        old,side,work,held,acq,bank=map(int,get())
        assert old==side==1 and work2==work and bool(work)==bool(at2)
        r.stdin.close();assert r.wait(timeout=5)==0
        return work,held2,ask_tx,reply_tx,proof,raw2,wire_parent,int(tx1),int(tx2)

def physical(mode,phase,cap,duplicate,host_cut,due,delivery):
    with TemporaryDirectory() as tmp,ExitStack() as stack:
        p=Path(tmp)
        H=stack.enter_context(role(p/'host','host'))
        S=stack.enter_context(role(p/'spare','spare'))
        J=stack.enter_context(role(p/'surveyor','surveyor'))
        rec=Cut(p/'inbox',BASE,OWNED,mode);stack.callback(rec.close)
        wire=F.Radio(cap);stack.callback(wire.close)
        def send(t,u,v,h,lost=False):
            if h is None:return None
            m=wire.send(str(float(t)),u,v,bytes.fromhex(h),lost)[2]
            return m.hex() if m is not None else None
        old=send(Q(1,2),'Surface2','B','4402')
        assert S('depart',str(SLOT),'B',send(SLOT,'B','Surface2',H('sample','Surface2',old)))
        assert send(Q(3,4),'Side','A','5a')=='5a'
        assert S('dock',str(SLOT+1))=='5202'
        term=Q(49,16);start=i.READY
        def hold(at,stage):
            grant=S('lease',str(at),str(term),str(due))
            data=send(at,'Surface2','P',grant)
            if data in PROOF:
                rec.offer([B,Event('spare',2,'support','docked',data,(B.id,A.id))],data,stage)
            else:
                # A process crash without any input is also real, but not
                # described as a failed transaction on a nonexistent packet.
                if stage!='normal':
                    prev=rec.child;prev.kill();assert prev.wait(timeout=4)<0
                    prev.stdin.close();prev.stdout.close();rec.go()
            return data
        first=hold(start,phase)
        second=hold(start+Q(1,128),'normal') if duplicate else None
        proof=send(host_cut,'B','P',H('replay-sample'),delivery=='lost')
        if proof==OLD_ASK:rec.offer([A])
        forward,closed,available=rec.snapshot()
        ready=['host',1] in closed and ['spare',2] in closed
        agreed=PROOF.get(forward['support']) if ready else None
        if mode=='index':
            lawful=agreed is not None and agreed>F.blackouts(F.HIDDEN)[0][1]+host_cut-i.HANDOFF
        else:
            lawful=agreed is not None and through(agreed,host_cut,i.PHYSICAL)
        go=lawful and end_at(host_cut)<=DEADLINE
        side=Q(49,16) if due==Q(25,8) else Q(3)
        assert send(side+i.SIDE,'Surface2','A',S('side',str(side),str(due)))=='5302'
        if go:
            assert J('lease',str(host_cut),'Surface2',available)==str(agreed)
            assert through(agreed,host_cut,i.PHYSICAL)
            assert H('survey','P',send(end_at(host_cut),'P','B','4d02'))
        else:
            assert all(F.visibility(F.START,F.pos(i.HANDOFF),F.HIDDEN))
        return go,first,second,proof,available,wire.tape,H('audit'),S('audit'),J('audit')

def main():
    rn=good=held=0
    with TemporaryDirectory() as tmp:
        e,heads=produce(Path(tmp),False)
        for p,c,r,h,o in product(('normal','before','after'),('stable','rebind-and-return'),
                 ('current','lost'),('clear','request-lost','reply-lost'),('no-old-out','old-out')):
            args=(p,e,heads,c,r,h,o)
            a=radio('index',*args);b=radio('whole',*args)
            assert a==b,args
            assert (a[0]==3) == (r=='current' or
                (p!='before' and c=='stable' and h=='clear' and o=='no-old-out')),(args,a)
            rn+=1;good+=bool(a[0]);held+=a[1]
        print('radio paired',rn,'full effects',good,'stale guard holds',held)
    fn=good=0
    for p,cap,dd,h,d,link in product(('normal','before','after'),(5,8),(False,True),
                (Q(121,64),Q(61,32)),(Q(49,16),Q(25,8)),('current','lost')):
        a=physical('index',p,cap,dd,h,d,link); b=physical('whole',p,cap,dd,h,d,link)
        assert a==b,(p,cap,dd,h,d,link)
        exp=d==Q(25,8) and h==Q(121,64) and link=='current' and (p!='before' or cap==8 and dd)
        assert a[0]==exp,(p,cap,dd,h,d,link,a)
        assert (a[2] is not None)==(dd and cap==8 and d==Q(25,8))
        fn+=1;good+=a[0]
    print('physical paired',fn,'full effects',good)
    print('broker delivery survives neither as a free notice nor as a free budget refund')
    print('a durable incomplete cut can compose after a real exit; it cannot extend a physical lease')
    print('all old and independent source obligations survive; matched durable reconstruction ties')
if __name__=='__main__':main()
