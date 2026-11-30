"""Separate actual activation, actual exact history, and visible evidence."""
from pathlib import Path
from sys import path,executable
from itertools import product
from tempfile import TemporaryDirectory
from subprocess import run,check_output
from collections import Counter
from activation import init,op,init_history,history
R=Path(__file__).resolve().parent
path.insert(0,str(R/'radio'))
from run import capture

def packet(trace,archive,mode):
    status,epoch=trace
    if status=='audit owed':
        assert epoch==8
        if mode=='split':return ('a',str(archive) if archive is not None else '-')
        # If source evidence is missing, a valid activation is still
        # reportable, but the exact audit is not paid.
        return ('a' if archive is None else str(archive),'-')
    assert status=='no audit'
    return ('n','-')

def decode(wire,mode):
    if wire=='-':return ('unknown',None)
    if wire=='n':return ('no audit',None)
    if wire=='a':return ('audit owed',None)
    if mode=='split' and wire in '012':return ('unknown',None)
    if mode=='split' and len(wire)==2 and 'a' in wire:
        v=wire.replace('a','')
        if v in '012':return ('audit owed',int(v))
    if mode=='bundle' and len(wire)==1 and wire in '012':
        return ('audit owed',int(wire))
    raise AssertionError(wire)

def transport(cap,contact,stale_first,qual,pack,mode='bundle'):
    wire=R/'radio/activation_transport'
    raw=check_output([str(wire),str(cap),str(int(contact)),str(int(stale_first)),str(int(qual)),*pack,str(int(mode=='split'))],text=True)
    side,msg,rx,tx=raw.split()
    return bool(int(side)),msg,int(rx),int(tx)

def main():
    receipts=tuple(capture(o) for o in range(3))
    assert receipts==(0,1,2)
    counts=Counter()
    with TemporaryDirectory() as t:
        root=Path(t)
        j=0
        for receipt,submitted,valid,crash,retained in product(receipts,(False,True),(False,True),
                                                           ('normal','before','after'),(False,True)):
            j+=1
            use=root/f'activity-{j}'
            hist=root/f'history-{j}'
            init(use,8)
            init_history(hist,receipt if retained else None)
            if submitted:
                q=run([executable,'-B',str(R/'activation.py'),str(use),str(8 if valid else 7),crash],capture_output=True)
                assert q.returncode==(0 if not valid or crash=='normal' else 72 if crash=='before' else 73)
            assert op(use,'read')==(('audit owed',8) if submitted and valid and crash!='before' else ('open',None))
            proof=op(use,'seal')
            owed=proof[0]=='audit owed'
            assert owed==(submitted and valid and crash!='before')
            # Same late invocation cannot create a new duty after the
            # certified no-audit close, or duplicate the old commitment.
            assert op(use,'activate',8)[0]==('same duty' if owed else 'activation closed')
            assert op(use,'seal')==proof and op(use,'read')==proof
            assert op(use,'rotate',9)==('rotated',9)
            assert op(use,'activate',8)==('wrong authority',None)
            assert op(use,'activate',9)[0]==('same duty' if owed else 'activation closed')
            assert op(use,'read')==proof # change in future authority is not a new old duty
            for cap,mode,contact,stale,qual,order in product((5,6,7),('split','bundle'),
                                    (False,True),(False,True),(False,True),(False,True)):
                p,r=packet(proof,history(hist),mode)
                if order:p,r=r,p
                side,msg,rx,tx=transport(cap,contact,stale,qual,(p,r,'-'),mode)
                consumer,exact=decode(msg,mode)
                assert side and rx<=cap
                assert consumer=='unknown' or (consumer=='audit owed')==owed
                assert exact is None or owed and retained and exact==receipt
                if not contact or not qual: assert consumer=='unknown'
                if owed:
                    paid=exact==receipt
                    counts['owed and exact' if paid else 'owed unresolved']+=1
                    assert paid==(retained and contact and qual and
                                  cap>=4+int(stale)+(1 if mode=='bundle' else 2))
                else:
                    counts['closed proved' if consumer=='no audit' else 'closed unknown']+=1
                    assert (consumer=='no audit')==(contact and qual and cap>=5+int(stale))
                if owed and retained and mode=='bundle' and contact and qual and not stale:
                    assert exact==receipt
    assert sum(counts.values())==6912,counts
    # Decisive evidence: identical transcript under late loss, but
    # different authoritative obligations. Silence never clears the debt.
    for old in ('0','n'):
        assert transport(5,False,False,True,(old,'-','-'))==(True,'-',4,1)
    # A duplicate from a qualified producer is not actually free.
    assert transport(6,True,False,True,('0','-','0'))==(True,'00',6,2)
    print(dict(sorted(counts.items())))
    print('Native one-byte joined activation+result fits cap 5. Silence never cancels durable debt.')
if __name__=='__main__':main()
