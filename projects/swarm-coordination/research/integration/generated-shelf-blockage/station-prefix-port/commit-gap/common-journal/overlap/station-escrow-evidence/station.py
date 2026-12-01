"""Replay one native warehouse repair via the exact cave closure compiler."""
from pathlib import Path
from subprocess import Popen,PIPE
from contextlib import ExitStack,contextmanager
from tempfile import TemporaryDirectory
from fractions import Fraction as Q
from unittest.mock import patch
import sys,json
sys.path.insert(0,str(Path(sys.argv[4]).resolve()))
import full, gap_wire
from policy import choose_offer,select
BOOK={
 'fixed':('fixed',False,False),
 'nomove':('move',False,False), 'transferred':('move',True,False),
 'ticket-lost':('move',True,True),
 'local-payment-old':('budget',False,False),'local-payment-new':('budget',True,False),
 'split-old':('split',False,False),'split-new':('split',True,False),
 'third-old':('third',False,False),'third-new':('third',True,False),
 'third-contended':('third',True,False),
 'default-old':('force',False,False),'default-new':('force',True,False)
}
wire_map={'A':'A','B':'Private','R':'Side'}

@contextmanager
def actor(root,name,*args):
    root.mkdir(exist_ok=True)
    cmd=[sys.executable,'-I',str(Path(__file__).with_name(name+'.py')),*map(str,args)]
    with Popen(cmd,text=True,cwd=root,stdin=PIPE,stdout=PIPE) as p:
        def send(*row):
            print(json.dumps(row),file=p.stdin,flush=True)
            s=p.stdout.readline()
            assert s
            return json.loads(s)
        try:yield send
        finally:
            p.stdin.close()
            assert p.wait(timeout=5)==0
            p.stdout.close()

def wrapped(case):
    mode,moved,lost=BOOK[case]
    installed_mode='move' if mode=='budget' else mode
    shared=case=='third-contended'
    class Floor(gap_wire.Tap):
        def offer(self,cut):
            if self.tape:return super().offer(cut)
            assert cut==self.at==45 and self.resample is not None
            resolved=self.recover(cut)
            assert resolved is not None
            _,rank=self.ask('read',cut)
            assert rank in (0,3)
            prefix=gap_wire.short(cut,rank)
            t=lambda f:str(Q(cut)+Q(f))
            def stamp(f):return str(float(tq(f)))
            def tq(f):return Q(cut)+Q(f)
            def send(f,src,dst,body,off=False):
                return self.radio.send(stamp(f),src,dst,body,off)
            def must(f,src,dst,body):
                assert send(f,src,dst,body)[2]==body
            with TemporaryDirectory() as d, ExitStack() as st:
                root=Path(d)
                hold=tq('7/8')
                args=lambda r:(r,'fixed' if mode=='fixed' or r=='R' else 'transferable',
                                1,tq('3/16'),tq('13/64'),hold)
                stores={role:st.enter_context(actor(root/('receipt-'+role),'provider',cut)) for role in wire_map}
                for role,slot in [('A','1/32'),('B','1/16'),('R','3/32')]:
                    if role=='R' and mode!='third':continue
                    a=send(slot,'B',wire_map[role],prefix)
                    assert stores[role]('store',cut,a[2].hex())==prefix.hex()
                # Two prior independent duties, one using the courier's
                # sender allowance. No control reads the station via this.
                must('1/8','Side','P',b'Q')
                must('9/64','J','Side' if shared else 'C',b'DIAG')
                with actor(root/'owner-A','owner',*args('A')) as tx:
                    ticket=tx('give',t('5/32')) if moved else None
                packet=send('5/32','A','Private',bytes.fromhex(ticket[-1]),lost)[2] if ticket else None
                if packet:
                    with actor(root/'owner-B','owner',*args('B')) as rx:
                        assert rx('install',t('5/32'),ticket[:-1]+[packet.hex()])
                        assert rx('install',t('5/32'),ticket[:-1]+[packet.hex()])
                owners={role:st.enter_context(actor(root/('owner-'+role),'owner',*args(role)))
                        for role in (('A','B','R') if mode=='third' else ('A','B'))}
                changed={role:p('close',t('13/64')) for role,p in owners.items()}
                certs={}
                for role,slot in [('A','7/32'),('B','15/64')]:
                    cert=owners[role]('fence',t(slot))
                    if cert:
                        must(slot,wire_map[role],'P',bytes.fromhex(cert[-1]))
                        certs[role]=cert
                assert set(certs)=={q for q in ('A','B') if not changed[q]}
                place_options={'J':'J','Side':'Surface2',None:None}
                with actor(root/'dispatch','dispatch',t('23/64'),t('1/2')) as courier:
                    planned=courier('stage',installed_mode,self.arm)
                    add='J' if mode=='budget' else planned
                    assert planned==choose_offer(installed_mode,'literal')
                if add:must('17/64','Far',place_options[add],b'AGED')
                # The station can send to copies but not to the courier.
                # A native attempt confirms no direct source observation.
                assert send('9/32','B','J',prefix,True)[2] is None
                cert=None
                trace=None
                if mode not in ('fixed','third') and certs:
                    proposal=next(iter(certs.values()))
                    trace=send('5/16','P','J',bytes.fromhex(proposal[-1]),mode=='force')
                    if trace[2]:
                        cert=['P',1,t('5/16'),str(hold),trace[2].hex()]
                # '30' in this reused interface means the local request
                # is enabled. In the warehouse it is a commissioned
                # read-only rank request, NOT a claim of station absence.
                with actor(root/'dispatch','dispatch',t('23/64'),t('1/2')) as courier:
                    assert courier('observe',['30',cert])
                with actor(root/'dispatch','dispatch',t('23/64'),t('1/2')) as courier:
                    to,receipt=courier('resume')
                known=None if not cert else {'85':'A','86':'B'}[cert[-1]]
                assert to==select(installed_mode,('30',known),'literal')
                observed=None
                rank_tx=[0,0]
                if to:
                    ep=wire_map[to]
                    query=send('3/8','J',ep,b'?')
                    assert query[:3]==((1,0,None) if shared else (1,1,b'?'))
                    # Checking this owner's actual local state is on
                    # the receipt service side, not the courier side.
                    _,_,closed=owners[to]('read',t('13/32'))
                    if not closed and query[2]:
                        data=stores[to]('fetch',cut,None)
                        rep=send('7/16',ep,'J',bytes.fromhex(data))
                        rank_tx=list(rep[:2])
                        if rep[2] is not None:
                            got=rep[2][0]
                            assert got>>4==cut%16 and got%16<=9
                            observed=got%16
                    # At this cut the sender already owed and spent 4
                    # bytes, plus one actual request. The other request
                    # cannot become a second physical alternative.
                    alt='Private' if ep!='Private' else 'A'
                    no=send('15/32','J',alt,b'?')
                    assert no[:3]==(0,0,None)
                self.tape.append(dict(cut=cut,rank=observed,place=add,provider=to,locals=changed,
                     installed=bool(packet),proof=known,qualification=list(trace[:2]) if trace else None,answer=rank_tx,
                     source_rank=rank,shared=shared))
                return observed
    return Floor

def main():
    selector=sys.argv[5] if len(sys.argv)>5 else None
    picks=[selector] if selector else list(BOOK)
    run=full.build()
    old=gap_wire.Tap
    for case in picks:
        for actual in ('before','after'):
            cl=wrapped(case)
            # Anchor every subclass directly to the ordinary parent,
            # restored before choosing the next family.
            with patch.object(gap_wire,'Tap',cl):
                a=full.trial(run,'scoped',actual,'inventory',5)
                b=full.trial(run,'literal',actual,'inventory',5)
            assert gap_wire.Tap is old and a==b,(case,actual)
            print(json.dumps(dict(case=case,**a),sort_keys=True),flush=True)
if __name__=='__main__':main()
