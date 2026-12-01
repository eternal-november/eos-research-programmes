"""Separate source actor and native radio; ground each receipt in actual delivery."""
from contextlib import closing,contextmanager
from pathlib import Path
from itertools import product
from fractions import Fraction
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
from hashlib import sha256
import json,sys
from model import A,B,H,D,SELF,worlds,compiled,direct,prefix,late,route
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from radio_io import Radio

here=Path(__file__).resolve().parent
FR='53070c010201'
job='cfcfcfcfcfcf'

@contextmanager
def onboard(root,file):
    with Popen([sys.executable,str(here/'actor.py'),str(file)],text=True,stdin=PIPE,stdout=PIPE,cwd=root) as p:
        def tell(*a):
            print(json.dumps(a),file=p.stdin,flush=True)
            reply=p.stdout.readline()
            assert reply
            return json.loads(reply)
        try:yield tell
        finally:
            p.stdin.close()
            assert p.wait(timeout=5)==0
            p.stdout.close()

def run(book,mode,trials,expect_old=True):
    with TemporaryDirectory() as d,closing(Radio(6)) as radio:
        root=Path(d)
        file=root/'frozen.json'
        file.write_text(json.dumps([[list(o),a,c] for o,(a,c) in sorted(book.items(),key=lambda t:str(t[0]))],
                                   sort_keys=True,separators=(',',':')))
        def wire(i,at,src,dst,word,lost=False):
            a,b,q,*_=radio.send(str(float(4*i+Fraction(at))),src,dst,bytes.fromhex(word),lost)
            assert a in (0,1) and b==(q is not None)
            return None if q is None else q.hex()
        results=[]
        for i,w in enumerate(trials):
            with onboard(root,file) as ctl:
                # C and P are distinct sources. Dropped capture is physically
                # absent at J, not erased from the source or from the audit.
                capture=wire(i,'0.125','C','J',hex(0x10+w.past)[2:],mode=='missing-capture')
                assert ctl('open',i,FR,capture)==[i,FR]
                prop=wire(i,'0.375','C','J','71')
                if mode in ('relative-early','missing-capture'):
                    edit=wire(i,'0.4375','P','J',hex(0x20+w.edit)[2:])
                else:edit=None
                a=ctl('admit',i,prop,edit)
                if a!=D:
                    paid=wire(i,'1.5','C',a,job)
                    assert ctl('paid',i,paid)
                assert wire(i,'1.75','B','Side','59')=='59'
            # Ordinary process replacement after admission and debit,
            # before the independent source changes its report route.
            with onboard(root,file) as ctl:
                before=ctl('read',i)
                assert before[4:]==[a,int(a!=D),None]
                if edit is None:
                    raw=wire(i,'2','P','J',hex(0x20+w.edit)[2:])
                    assert (raw is None)==(a==SELF)
                qualified=wire(i,'2.125','P','J',('30' if route(w)==A else '31'))
                assert (qualified is None)==(a==SELF)
                to,data=ctl('send',i,qualified)
                delivery=wire(i,'2.25','J',to,data,to!=route(w))
                assert ctl('close',i,delivery)==(FR if expect_old else delivery)
                assert (ctl('read',i)[-1]==FR)==(delivery==FR)
                results.append([a,to,delivery,before[5]])
        return results,radio.tape,sha256(file.read_bytes()).hexdigest()

def serial_relation(rows,mode,firsts):
    """Report pointwise feasibility; do not pretend it constructs a controller."""
    return all(any(a!=route(w) for a in firsts) for w in rows)

def run_main():
    for mode,actions,admitted,edits in (
        ('relative-late',(A,B),False,(0,1)),
        ('missing-capture',(A,B),False,(0,1)),
        ('relative-early',(A,B),True,(0,1)),
        ('relative-late',(H,A,B),True,(0,1)),
        ('relative-late',(A,B),True,(0,)),
        ('relative-late',(SELF,A,B),False,(0,1)),
        ('relative-early',(SELF,A,B),True,(0,1)),
    ):
        # Repeat owners' changes; no reset of the onboard persistent ledger or broker.
        rows=worlds(edits)
        ct=compiled(rows,mode,actions)
        dc=direct(rows,mode,actions)
        assert ct==dc and serial_relation(rows,mode,actions)
        runs=0
        for w,v in product(rows,repeat=2):
            a=run(ct,mode,[w,v])
            b=run(dc,mode,[w,v])
            assert a==b
            assert all((t[0]!=D)==admitted and t[2]==FR for t in a[0])
            runs+=1
        print(json.dumps(dict(mode=mode,options=actions,edits=edits,paired_sequences=runs,
                         old_per_arm=2*runs,new_per_arm=2*runs*admitted,
                         exact_native_trace_agreement=True),sort_keys=True),flush=True)
    # For each locally visible capture and each forced admission, test
    # both hidden next settings. An unavailable older delivery is observed
    # in the native radio, not scored solely from the itinerary table.
    rows=worlds((0,1))
    proved=compiled(rows,'relative-late',(A,B))
    for option in (A,B):
        wrong={o:(option,r) for o,(_,r) in proved.items()}
        outcomes=[]
        for w in rows:
            result,tape,_=run(wrong,'relative-late',[w],False)
            row=result[0]
            assert row[3]==1 and row[0]==option and row[1]==route(w)
            raw,(paidtx,paidrx,got,*_)=tape[-1]
            assert raw.endswith(' 0 '+route(w)) and paidtx and (got is not None)==bool(paidrx)
            assert (row[2]==FR)==(option!=route(w))
            outcomes.append(row[2]==FR)
        assert sum(outcomes)==2
        print(json.dumps(dict(forced_pay=option,older_completed=sum(outcomes),
                         histories=len(rows),independent_preserved=len(rows)),sort_keys=True))
    # It is not enough to check whether the added payment competes
    # directly with the old payload. This receiver is the old observer.
    for fallback in (A,B):
        wrong={o:(SELF,{'missing':fallback}) for o in proved}
        outcomes=[]
        for w in rows:
            result,tape,_=run(wrong,'relative-late',[w],False)
            late=tape[-2][1]
            final=tape[-1][1]
            assert late[:3]==(1,0,None)
            row=result[0]
            assert row[3]==1 and row[0]==SELF
            assert (row[2]==FR)==(fallback==route(w))==(final[2] is not None)
            outcomes.append(row[2]==FR)
        assert sum(outcomes)==2
        print(json.dumps(dict(forced_spend_observer=SELF,static_recovery=fallback,
                         settled=sum(outcomes),histories=len(rows)),sort_keys=True))
if __name__=='__main__':run_main()
