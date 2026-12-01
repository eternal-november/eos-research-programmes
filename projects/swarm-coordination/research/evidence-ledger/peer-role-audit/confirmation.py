"""Charged peer transfer of report custody, distinct from permission to act."""
from contextlib import contextmanager
from subprocess import Popen,PIPE
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import json,sys,sqlite3
from joined_replay import run,radio_send
HERE=Path(__file__).resolve().parent
SUFFIX=('ready','accept-erased','grant-erased','grant-on-boundary','grant-on-boundary-reserved','reply-erased','publication-erased')

@contextmanager
def receiver(root,source):
    path=root/'new-residual';path.mkdir()
    with Popen([sys.executable,'-I',str(HERE/'receiver.py'),str(source)],
                stdin=PIPE,stdout=PIPE,text=True,cwd=path) as p:
        def ask(*args):
            print(json.dumps(args),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        try:yield ask
        finally:
            p.stdin.close()
            assert p.wait(timeout=3)==0
            p.stdout.close()

def finish(root,source,r,route,w,c,term,event):
    # At this boundary C is exactly the original route recipient; it is
    # allowed to determine from its own receive whether it still needs help.
    if term is not None:return None
    K=bytes((source,12,1));f=(b'F'+K+bytes([2,2])).hex();g=(b'G'+K+bytes([2,2])).hex()
    with receiver(root,source) as a,sqlite3.connect(root/'route-custody.sqlite') as owner:
        owner.execute('create table stage (who text, key text, generation int)')
        owner.execute('insert into stage values(?,?,?)',('C',K.hex(),2))
        # The owner learns agreement only from the actually delivered ACK.
        offer=radio_send(r,'9.25','C','A',f)
        reply=radio_send(r,'10.375','A','C',a('offer',offer),event=='accept-erased')
        assigned=(reply==f)
        if assigned:
            with owner:
                assert owner.execute("update stage set who='A' where who='C' and key=? and generation=2",(K.hex(),)).rowcount==1
        dt='10.75' if event in ('grant-on-boundary','grant-on-boundary-reserved') else '10.625'
        authorization=radio_send(r,dt,'C','A',g if assigned else None,event=='grant-erased')
        request=radio_send(r,'11.5','A','P',a('grant',authorization))
        result=None
        if request:
            assert request==g and assigned
            # Trusted scope issued by C, delivered in A's actual request.
            # This obtains only the previously committed exact effect.
            old=w('audit')[1]
            if old:
                answer_cut='11.875' if event=='grant-on-boundary-reserved' else '11.75'
                result=radio_send(r,answer_cut,'P','A',old[0][2],event=='reply-erased')
        publication=radio_send(r,'12.625','A','C',a('reply',result),event=='publication-erased')
        if c('peer-receipt',publication)=='release':
            assert route('release')==(1,)
            assert route('overlap')==(1,4)
        else:assert route('read')[0]==1
        local=a('status')
        assert local==[True,authorization is not None]
        return assigned,local,bool(request),bool(result),bool(publication),route('read')[0]

def main():
    result={}
    for source,prior,event,original in product((7,9),(False,True),SUFFIX,('no-send','wire-loss')):
        base='missed-state' if original=='no-send' else 'serial'
        lost=original=='wire-loss'
        has_effect=prior or lost
        with TemporaryDirectory() as d:
            a,b=(Path(d)/name for name in ('compiled','direct'))
            a.mkdir();b.mkdir()
            x=run(a,source,prior,base,'overlap',lost,'checked',lambda *args: finish(*args,event))
            y=run(b,source,prior,base,'overlap',lost,'direct',lambda *args: finish(*args,event))
            assert x==y
            _,s=x
        assert s[0]==(event!='accept-erased')
        assert s[2]==(event not in ('accept-erased','grant-erased'))
        assert s[3]==(has_effect and event in ('ready','grant-on-boundary-reserved','publication-erased'))
        assert s[4]==(has_effect and event in ('ready','grant-on-boundary-reserved')) and s[5]==(not s[4])
        result[source,prior,event,original]=s
    for src,prior,original in product((7,9),(False,True),('no-send','wire-loss')):
        absent=result[src,prior,'accept-erased',original]
        missed=result[src,prior,'grant-erased',original]
        assert absent[1:]==missed[1:] and absent[0]!=missed[0]
    assert sum(s[4] for s in result.values())==12
    print('56 paired native residual episodes: same local view after lost acceptance vs lost current grant, different source assignment')
    print('twelve exact late outcomes; boundary blocks the old answer slot, reserving the first later slot recovers it')
    print('publisher cannot know issuer accepted; missing proof does not authorize a read or certify release')

if __name__=='__main__':main()
