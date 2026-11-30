from pathlib import Path
from subprocess import Popen,PIPE,run
from sys import path,executable
from itertools import product
from tempfile import TemporaryDirectory
from collections import Counter
import json
from escrow import Ticket,receiver,hold,tx,wire
import journal
R=Path(__file__).resolve().parent
path.insert(0,str(R/'radio'))
from run import capture

def bank_state(db,t):
    with tx(db) as d:return d.execute('select state from slots where name=? and token=?',(t.duty,wire(t))).fetchone()

def physical(bits):return int(bits[0]),bits[1],int(bits[2]),int(bits[3])
def one(root,cap,physical_new,attempt,crash,export,value):
    p= root/'base'; b=root/'far'; old=root/'old'
    receiver(p,cap,4,'Base:7',8,3);receiver(b,cap,4,'Far:7',8,3)
    journal.init(old)
    t=Ticket('reserved primary','named-entry','Base:7',8,1,3)
    assert hold(p,t)=='held'
    if attempt:
        with tx(p) as d:d.execute("update slots set state='submitted' where name=?",(t.duty,))
    radio=Popen([R/'radio/retarget',str(cap),str(int(attempt)),str(value)],stdin=PIPE,stdout=PIPE,text=True)
    try:
        first=physical(radio.stdout.readline().split())
        assert first==(2,'B' if attempt else '-',4+int(attempt),4)
        if attempt:
            proc=run([executable,'-B',str(R/'journal.py'),str(old),str(value),crash],capture_output=True)
            assert proc.returncode=={'normal':0,'before':71,'after':73}[crash]
        # Old effect is retired before the new owner can settle.
        proof=journal.fence(old) if export!='open' else None
        claim=proof if export=='delivered' else None
        if proof is not None:
            assert journal.old_effect(old,value)=='fenced' 
        if claim:
            assert journal.old_effect(old,value)=='fenced'
            if not attempt:
                # Fenced before any old submission; no native previous
                # byte at this receiver needs to be accounted.
                with tx(p) as d:d.execute("update slots set state='returned' where name=? and state='held'",(t.duty,))
        db,resource=(b,'Far:7') if physical_new else (p,'Base:7')
        nxt=Ticket('reserved successor','named-entry',resource,8,1,3)
        available=hold(db,nxt)=='held'
        assert available==(physical_new or cap==6 or export=='delivered' and not attempt)
        act='-'
        if claim is None:
            assert journal.successor(db,nxt,None)=='missing or resolved'
            decision='unknown'
        elif claim[2]=='settled':
            assert claim[-1]==value and journal.successor(db,nxt,claim)=='missing or resolved'
            decision='recover prior exact'
        else:
            got=journal.successor(db,nxt,claim)
            if available:
                assert got=='go';act='F' if physical_new else 'B';decision='new settlement'
                assert journal.successor(db,nxt,claim)=='no reservation'
            else:
                assert got=='no reservation';decision='old debt still owed'
        out,_=radio.communicate(act+'\n')
        assert radio.returncode==0
        second=physical(out.split())
        assert second[0]==2 and second[1]==act
        # Fence does not erase the original native charged byte.
        assert second[2]==first[2]+int(act=='B') and second[3]==first[3]+int(act=='F')
        if act!='-':
            assert journal.settle_new(db,nxt,'wrong:7',value)=='wrong receiver'
            assert journal.settle_new(db,nxt,resource,value)=='committed'
            assert journal.settle_new(db,nxt,resource,value)=='exact prior'
        if attempt:assert bank_state(p,t)==('submitted',)
        return decision
    finally:
        if radio.poll() is None:radio.kill();radio.communicate()

def main():
    values=[capture(o) for o in range(3)]; assert values==[0,1,2]
    c=Counter()
    for cap,phy,attempt,crash,export,value in product((5,6),(False,True),(False,True),
                                                           ('normal','before','after'),('open','lost','delivered'),values):
        with TemporaryDirectory() as t:c[one(Path(t),cap,phy,attempt,crash,export,value)]+=1
    assert sum(c.values())==216
    # Matched failure: same proof of unsettled, different actual bank.
    assert c['old debt still owed']==3 and c['unknown']==144
    print(dict(sorted(c.items())))
    print('Old terminal proof transfers settlement identity, not already spent airtime.')
if __name__=='__main__':main()
