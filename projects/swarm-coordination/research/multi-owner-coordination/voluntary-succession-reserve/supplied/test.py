from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import contextmanager,closing,ExitStack
from subprocess import Popen,PIPE
from itertools import product
import sys,json
ROOT=Path(sys.argv[1]).resolve()
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'held/input'))
from radio_io import Radio

@contextmanager
def actor(home,script,*args):
    home.mkdir()
    p=Popen([sys.executable,'-I',str(HERE/script),*args],cwd=home,stdin=PIPE,stdout=PIPE,text=True)
    try:
        def call(*item):
            print(json.dumps(item),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        yield call
    finally:
        p.stdin.close(); assert p.wait(timeout=5)==0;p.stdout.close()

def send(r,t,a,b,x,lost=False):
    if x is None:return None
    z=r.send(t,a,b,bytes.fromhex(x),lost)
    return z[2].hex() if z[2] else None

def run(home,kind,old,turn,cap,held,radio_fault,witness):
    home.mkdir()
    with ExitStack() as st:
        first=st.enter_context(actor(home/'old','owner.py',str(ROOT),'7','old'))
        other=st.enter_context(actor(home/'new','owner.py',str(ROOT),'9','entrant'))
        diag=st.enter_context(actor(home/'safe','owner.py',str(ROOT),'9','own-demand'))
        lender=st.enter_context(actor(home/'acct','accounts.py',kind,str(cap)))
        r=st.enter_context(closing(Radio(6)))
        exact=diag('effect');assert exact and send(r,'5.5','Side','Far',exact)==exact
        # Separate already owed diagnostic can occupy the receive window.
        if held:assert send(r,'6.625','P','J','44')=='44'
        x=first('effect') if old else None
        snap=first('current')
        if turn=='live' and not old:
            # Genuinely empty at capture, but a still authorized pending
            # action may exercise the exact older claim before the handoff.
            assert snap.startswith('05')
            assert first('effect')
        close=first('seal') if turn=='seal' else snap
        heard=send(r,'7.625' if radio_fault!='retimed' else '7.75','C','J',close,radio_fault=='lost')
        oldstatus=lender('observe-old','C','J',heard)
        if turn=='seal' and not old:assert first('effect') is None
        booked=lender('offer')
        grant=send(r,'9','J','B',booked,witness=='grant-lost')
        # Separate effect process consumes only the recognized grant;
        # its actual source produces the historical receipt.
        assert other('effect') is None
        result=other('licensed-effect','J','B',grant)
        receipt=send(r,'10.125','B','J',result,witness=='receipt-lost')
        booked_pay=lender('survey-spent','B','J',receipt)
        first_a=first('audit');second_a=other('audit')
        data=lender('ledger')
        retired=oldstatus=='retired'
        assert retired==(turn=='seal' and not old and heard==close)
        assert bool(booked)==(cap==8 or retired)
        assert bool(result)==(bool(booked) and witness!='grant-lost')
        assert booked_pay==(result is not None and witness!='receipt-lost')
        engaged=sum(v for k,v,state in data if state!='retired')
        assert engaged<=cap
        assert len(first_a[1])==int(old or turn=='live') and len(second_a[1])==int(bool(result))
        # Effect acknowledgement outage changes the claim's remaining
        # status, not the original backing, nor proof of non-use.
        assert next((s for k,v,s in data if k=='entrant'),None)==(
            (('spent' if booked_pay else 'held') if booked else None))
        return (oldstatus,bool(booked),bool(result),booked_pay,data,first_a,second_a,r.tape)

def main():
    for i,c in enumerate(product((False,True),('seal','live'),(4,8),(False,True),
                                   ('normal','lost','retimed'),('ok','grant-lost','receipt-lost'))):
        with TemporaryDirectory() as p:
            a,b=[run(Path(p)/n,n,*c) for n in ('qualified','direct')]
        assert a==b
        print(json.dumps(dict(case=c,state=a[:5])),flush=True)
if __name__=='__main__':main()
