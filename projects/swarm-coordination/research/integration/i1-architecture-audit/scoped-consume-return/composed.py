"""Join source-local consumption and separately enforced receive credit."""
from collections import Counter
from contextlib import closing
from itertools import product
from pathlib import Path
from subprocess import Popen, PIPE
from tempfile import TemporaryDirectory
import sys

BIN=Path(sys.argv[2]).resolve()
import probe as p

# Explicit closed replay dictionary for native exact results. The remote
# report is a name for an exact value, not a fresh physical observation.
CODES={'o0':(1,0,2,1),'n1':(3,1,2,2),'n2':(4,2,2,3)}
ENCODE={k:v for v,k in CODES.items()}
assert len(ENCODE)==len(CODES)

class Wire:
    def __init__(self, cap):
        self.child=Popen([BIN,str(cap)],stdin=PIPE,stdout=PIPE,text=True)
    def event(self,verb,t,value='-',available=True):
        assert self.child.poll() is None
        self.child.stdin.write(f'{verb} {t} {value} {int(available)}\n')
        self.child.stdin.flush()
        result=self.child.stdout.readline().split()
        assert len(result)==3,(verb,t,result,self.child.poll())
        return (result[0],int(result[1]),bool(int(result[2])))
    def __enter__(self):
        return self
    def __exit__(self,* exc):
        self.child.stdin.close()
        status=self.child.wait()
        self.child.stdout.close()
        if exc[0] is None:
            assert status==0

def run(path,cap,mode,reachable,paid,fault,arm):
    n=p.native
    with closing(n.w.j.connect(path)) as c:
        n.w.init(c)
        p.install(c,p.GRANTS,True)
    if paid:
        n.settle(path,(10,0,0),0,'after','core')
    else:
        n.invoke(path,'ambient',0,'abort',crash=52)
    n.invoke(path,'transition',*p.GRANTS[0])
    with Wire(cap) as wire:
        assert wire.event('work',4,'s0')==('s0',2,False)
        assert n.invoke(path,'ambient',3)[2:]==[3,4]
        assert wire.event('work',5,'keep')==('keep',6,False)
        if mode=='held':
            assert wire.event('reserve',7)==('held',6,True)
        else:
            assert wire.event('look',7)==('room',6,False)
        excluded=(mode=='held' and cap==8)
        assert wire.event('rival',8,'xx')==(
            ('held-out',6,True) if excluded else ('xx',8,mode=='held'))
        may_finish=mode=='held'
        if mode=='late':
            may_finish=cap==10
            assert wire.event('reserve',8)==(('held',8,True) if may_finish else ('full',8,False))
        if fault:
            n.invoke(path,'transition',*p.GRANTS[1])
        with closing(n.w.j.connect(path)) as c:
            before=c.execute('select count(*) from motion').fetchone()[0]
            kind,result=p.consume(c,9,arm)
            assert kind==('historical' if paid else 'fresh')
            after=c.execute('select count(*) from motion').fetchone()[0]
            assert after-before==int(not paid)
            assert n.w.plant.native(c).agents[3].x==3
            assert tuple(n.w.j.resolved(c,p.OLD))==tuple(result)
        symbol=ENCODE[tuple(result)]
        reply=wire.event('result',10,symbol,reachable)
        remote=None if reply[0]=='-' else CODES[reply[0]]
        offered=reachable and (cap==10 or excluded)
        assert bool(remote)==offered
        assert reply[1]==(6 if excluded else 8)+2*offered
        assert reply[2]==(may_finish and not offered)
        if remote:
            assert remote==tuple(result)
        # Durable state of the local effect is independent of report duty.
        assert n.invoke(path,'current')==list(p.GRANTS[int(fault)])
        return result, remote, excluded

if __name__=='__main__':
    counts=Counter()
    for cap,mode,reachable,paid,fault in product((8,10),('snapshot','held','late'),(False,True),(False,True),(False,True)):
        with TemporaryDirectory() as tmp:
            d=Path(tmp)
            a=run(d/'typed',cap,mode,reachable,paid,fault,'core')
            b=run(d/'direct',cap,mode,reachable,paid,fault,'direct')
            assert a==b
            counts['actual source histories']+=1
            counts['result callbacks']+=int(a[1] is not None)
            if a[1] is None: counts['locally settled, return still owed']+=1
    for k in sorted(counts):
        print(k+':',counts[k])
    print('A snapshot cannot protect the unspent bytes; a hold cannot deliver across a lost path.')
