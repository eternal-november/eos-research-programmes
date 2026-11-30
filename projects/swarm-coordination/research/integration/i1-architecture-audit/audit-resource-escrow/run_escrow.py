from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from subprocess import run,check_output
from sys import path,executable
import json
from dataclasses import replace
from escrow import issue,activate,hold,closure,return_unused,submit,read,receiver,authority,wire
R=Path(__file__).resolve().parent
path.insert(0,str(R/'radio'))
from run import capture

def invoke(store,op,name,crash=False):
    p=run([executable,'-B',str(R/'escrow.py'),str(store),op,name,
           'crash' if crash else 'normal'],capture_output=True)
    assert p.returncode in (0,73),p.stderr
    return None if p.returncode==73 else json.loads(p.stdout)

def broker(cap,link,extra,payloads):
    args=[R/'radio/escrow_transport',cap,int(link),int(extra),*(list(payloads)+['-','-'])[:2]]
    side,wire,rx=check_output([str(x) for x in args],text=True).split()
    return side=='1',wire,int(rx)

def trial(path,cap,first_name,hold_crash,activation_crash,fate,contact,extra,values):
    bank=path/'bank'; a=path/'A';b=path/'B'
    receiver(bank,cap);authority(a);authority(b); owners={'A':a,'B':b}
    ta=issue(first_name);tb=issue('B' if first_name=='A' else 'A')
    assert invoke(bank,'hold',ta.duty,hold_crash)==(None if hold_crash else 'held')
    # A lost hold grant is recoverable as the very same scoped right.
    assert hold(bank,ta)=='held'
    # Before closure or allocation release, the second defers at cap 5.
    assert hold(bank,tb)==('full' if cap==5 else 'held')
    active=[]
    if fate=='fenced':
        fence=closure(owners[ta.duty],ta)
        assert not return_unused(bank,ta,('fenced',wire(tb)))
        assert return_unused(bank,ta,fence)
        assert activate(owners[ta.duty],ta)=='closed or unavailable'
        assert hold(bank,tb)=='held'
    elif fate=='active':
        v=invoke(owners[ta.duty],'activate',ta.duty,activation_crash)
        assert v==(None if activation_crash else 'active')
        assert read(owners[ta.duty],ta)==('active',wire(ta))
        assert closure(owners[ta.duty],ta) is None and not return_unused(bank,ta,None)
        active.append(ta)
    else:
        # Silence and a predictor's unspent-window observation don't
        # guarantee the granted writer cannot create a live audit.
        assert read(owners[ta.duty],ta) is None
        assert not return_unused(bank,ta,None)
    if cap==6 or fate=='fenced':
        assert activate(owners[tb.duty],tb)=='active'
        active.append(tb)
    else:assert read(owners[tb.duty],tb) is None
    packets=[]
    assert len(active)<=cap-4
    for t in active:
        proof=read(owners[t.duty],t)
        assert submit(bank,t,proof,'entry-cut/other',values[t.duty]) is None
        msg=submit(bank,t,proof,t.evidence,values[t.duty])
        assert msg is not None
        assert submit(bank,t,proof,t.evidence,values[t.duty]) is None
        packets.append(msg)
    side,got,rx=broker(cap,contact,extra,packets)
    assert side and rx<=cap
    assert got==(''.join(packets[:cap-4-int(extra)]) or '-') if contact else got=='-'
    if not contact:
        for t in active:
            assert read(owners[t.duty],t)==('active',wire(t))
    assert (got!='-' and len(got)==len(active)) or not active or not contact or extra
    return len(active),got,rx

def main():
    values0=[capture(i) for i in range(3)]
    assert values0==[0,1,2]
    c=Counter()
    for cap,name,h,a,f,link,extra in product((5,6),('A','B'),(False,True),(False,True),
                                           ('fenced','active','silent'),(False,True),(False,True)):
        with TemporaryDirectory() as t:
            n,g,rx=trial(Path(t),cap,name,h,a,f,link,extra,{'A':values0[1],'B':values0[1]})
        c['admitted']+=n;c['all admitted delivered']+=int(g!='-' and len(g)==n)
        c['side delivered']+=1
    # Same value in the old records is not evidence they are the same
    # obligation. Without escrow both local calls can claim one byte each.
    assert broker(5,True,False,['b','y'])==(True,'b',5)
    assert broker(5,True,False,['y','b'])==(True,'y',5)
    assert broker(6,True,False,['b','y'])==(True,'by',6)
    for cap in (5,6):
        with TemporaryDirectory() as d:
            bank=Path(d)/'bank'; receiver(bank,cap)
            with ThreadPoolExecutor(2) as pool:
                jobs=[pool.submit(invoke,bank,'hold',name) for name in ('A','B')]
                settled=sorted(job.result() for job in jobs)
            assert settled==(['full','held'] if cap==5 else ['held','held'])
    with TemporaryDirectory() as d:
        bank=Path(d)/'weighted'; receiver(bank,7)
        a,b=issue('A'),issue('B')
        assert hold(bank,replace(a,window=4))=='unqualified'
        assert hold(bank,replace(a,size=2))=='held'
        assert hold(bank,replace(b,size=2))=='full'
        assert hold(bank,b)=='held'
    assert c['side delivered']==192
    print(dict(sorted(c.items())))
    print('Held promises reserve jointly; live or unproven holds are not recyclable.')
if __name__=='__main__':main()
