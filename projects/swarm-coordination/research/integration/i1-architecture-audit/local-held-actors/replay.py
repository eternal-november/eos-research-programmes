"""Fault-tape runner. Independent actors make policy choices on delivered input."""
from contextlib import ExitStack
from itertools import product
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
import json,sys
from machine import Frame,TERMINAL,LIVE,GRANT,NEW,ROOT,actual
sys.path.insert(0,str(ROOT/'input'))
from radio_io import Radio

MODES=('serial','occupied','missed-state','missed-grant','revoked','wrong')
HERE=Path(__file__).resolve().parent

class Port:
    def __init__(self,root,name,args):
        self.cwd=root/name
        self.cwd.mkdir()
        # No shared working directory or driver globals for local policies.
        self.p=Popen([sys.executable,'-I',str(HERE/f'{name if name=="writer" else "actor"}.py'),*args],
                 cwd=self.cwd,stdin=PIPE,stdout=PIPE,text=True)
    def __enter__(self):return self
    def __exit__(self,*exc):
        self.p.stdin.close()
        self.p.stdout.close()
        assert self.p.wait(timeout=4)==0
    def __call__(self,*x):
        self.p.stdin.write(json.dumps(x,separators=(',',':'))+'\n')
        self.p.stdin.flush()
        line=self.p.stdout.readline()
        assert line
        return json.loads(line)

def radio_send(r,t,src,to,x,miss=False):
    if x is None:return None
    got=r.send(t,src,to,bytes.fromhex(x),off=miss)[2]
    return got.hex() if got else None

def run(root,source,prior,mode,which,lost,kind):
    r=Radio(6)
    vda=Popen([str(ROOT/'vda/accepted_extension'),'serve'],stdin=PIPE,stdout=PIPE,text=True)
    def route(x):
        print(x,file=vda.stdin,flush=True)
        return tuple(map(int,vda.stdout.readline().split()))
    try:
        with ExitStack() as E:
            w=E.enter_context(Port(root,'writer',[str(source)]))
            o,j,c=[E.enter_context(Port(root,name,[name,str(source),kind])) for name in ('old','new','route')]
            key=(source,12,1)
            assert route('grant')==(1,3,3)
            # Independent actual stop and packet, independent of refusal.
            side=root/'side'
            assert actual.op(str(side),'start',['side'])=='ready'
            assert actual.op(str(side),'apply',['0','0','1','0','direct'])==[0,0,-1,1]
            d=r.send('2.04','B','Far',b'G')[2]
            assert d==b'G'
            if prior:assert Frame.from_wire(bytes.fromhex(w('initial-effect'))).kind==TERMINAL
            approved=o('locally-observed',w('allocate'))
            assert approved is not None
            assert w('old-fenced') is None
            early=route(which)
            assert early==((0,3) if which=='overlap' else (1,4))
            if mode=='wrong':
                wrong=Frame.from_wire(bytes.fromhex(approved))
                approved=Frame(wrong.kind,source,11,1,wrong.who,wrong.value).wire().hex()
            captured=radio_send(r,'5.125','C','J',approved,mode=='missed-state')
            g=Frame(GRANT,*key,NEW,1).wire().hex()
            w('live-permission',True)
            grant=radio_send(r,'5.5' if mode=='occupied' else '6.375','P','J',g,mode=='missed-grant')
            action=j('decide',captured,grant)
            assert action in ('replay-receipt','apply-live','hold')
            if mode=='revoked':w('live-permission',False)
            # This is a local-device call, not a free peer query.
            answer=w('commit',captured,grant) if action=='apply-live' else None
            publication=j('writer-reply',answer)
            term=radio_send(r,'8.125','J','C',publication,lost)
            if term is not None:assert term==publication==w('audit')[1][0][2]
            move=c('peer-receipt',term)
            if move=='release':
                assert route('read')[0]==1 and route('release')==(1,)
            else:assert move=='hold'
            if which=='overlap':assert route(which)==((1,4) if term else (0,3))
            phy,effects=w('audit')
            assert len(effects)==int(prior or answer is not None)
            assert actual.op(str(side),'evaluate',[])[1]==[(0,0,1,0)]
            heard=j('local-publication-status')
            assert heard==('sent-without-route-confirmation' if publication else 'pending-no-exact-result')
            assert route('read')[0]==int(term is None)
            return (captured,grant),action,heard,term,phy,effects,tuple(r.tape),route('read')
    finally:
        r.close()
        vda.stdin.close()
        vda.stdout.close()
        assert vda.wait(timeout=4)==0

def main():
    out={}
    for src,prior,mode,which,lost in product((7,9),(False,True),MODES,('overlap','disjoint'),(False,True)):
        with TemporaryDirectory() as tmp:
            base=Path(tmp)
            for n in ('compiled','ordinary'):(base/n).mkdir()
            t=run(base/'compiled',src,prior,mode,which,lost,'checked')
            other=run(base/'ordinary',src,prior,mode,which,lost,'direct')
            assert t==other
            out[src,prior,mode,which,lost]=t
    for src in (7,9):
        a=out[src,True,'missed-state','overlap',False]
        b=out[src,False,'missed-state','overlap',False]
        assert a[:4]==b[:4] and a[1]=='hold' and a[4:6]!=b[4:6]
        # Sender cannot know that the route reached its recipient.
        x=out[src,False,'serial','overlap',False]
        y=out[src,False,'serial','overlap',True]
        assert x[:3]==y[:3] and x[2]=='sent-without-route-confirmation' and bool(x[3]) and not y[3]
        # Local advice was once allowed, but the actual commit writer saw revocation.
        z=out[src,False,'revoked','overlap',False]
        assert z[1]=='apply-live' and not z[3] and not z[5]
    count=sum(t[3] is not None for t in out.values())
    assert len(out)==96 and count==20
    print('96 paired native role-process executions; 20 exact delivered route releases')
    print('peer delivery loss makes different effect histories indistinguishable; no local exact receipt')
    print('sender cannot know route publication arrived; current writer rejects post-proposal revocation')
    print('independent stop and diagnostic run in every declared replay; no online planner')

if __name__=='__main__':main()
