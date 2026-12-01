"""Transfer the opacity rule to reports of actual old physical effects."""
from contextlib import closing
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sqlite3,sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'held'))
from replay import Port,Radio
from narrow_vault import initialize

def exercise(where,source,cut,authority,ref):
    with TemporaryDirectory(dir=where) as d:
        root=Path(d)
        radio=Radio(6)
        try:
            def wire(t,u,v,body):
                return radio.send(str(t),u,v,body)[2]
            def call(op,args):
                p=run([sys.executable,'-B',str(HERE/'narrow_vault.py'),op,ref,str(root/'vault.sqlite')],
                    input=json.dumps(args),capture_output=True,text=True,timeout=8,cwd=root)
                return p
            with Port(root,'writer',[str(source)]) as w, closing(sqlite3.connect(root/'authority.sqlite')) as c:
                c.execute('create table allocation (id int primary key, generation int)')
                c.execute('insert into allocation values (1,13)')
                c.execute('create table pending (job int primary key, body text)')
                actual=w('initial-effect')
                assert actual and w('old-fenced') is None
                raw=bytes.fromhex(actual)
                assert wire(.0625,'C','J',raw)==raw
                c.execute('insert into pending values (?,?)',(12,actual))
                c.commit()
                assert wire(3.6875,'P','J',b'OLDER!')==b'OLDER!'
                acquired=wire(3.75,'J','A',raw)
                assert acquired==raw
                p=call('observe',[12,13,acquired.hex(),cut])
                assert p.returncode==81 and not p.stdout
                with c:c.execute('update allocation set generation=14')
                with sqlite3.connect(root/'vault.sqlite') as vc:
                    initialize(vc)
                    vc.execute("insert into permits values ('T011',12,13,14,'21/4')")
                permit=wire(4.875,'P','A',b'T011') if authority!='absent' else None
                current=c.execute('select generation from allocation').fetchone()[0]
                x=call('receipt-only',[12,13,current,permit.decode() if permit else None,'41/8'])
                assert x.returncode==0,x.stderr
                result=json.loads(x.stdout)
                assert result in (None,'K00c') and actual not in x.stdout
                if authority=='rebound':
                    with c:c.execute('update allocation set generation=15')
                sent=result is not None and c.execute('select generation from allocation').fetchone()[0]==current
                if sent:
                    assert wire(5.125,'A','J',result.encode())==result.encode()
                    with c:c.execute('delete from pending where job=12')
                # An independent action actually uses the brake even when
                # the pending earlier result is left in the archive.
                from replay import actual as brake
                other=root/'other'
                assert brake.op(str(other),'start',['side'])=='ready'
                assert brake.op(str(other),'apply',['0','0','1','0','direct'])==[0,0,-1,1]
                assert wire(6.75,'B','Far',b'D')==b'D'
                phy,effects=w('audit')
                assert len(effects)==1 and effects[0][2]==actual
                assert c.execute('select body from pending').fetchall()==([] if sent else [(actual,)])
                return sent,phy,effects,tuple(radio.tape)
        finally:radio.close()

def main():
    with TemporaryDirectory() as d:
        for source,cut,authority in product((7,9),('before','after'),('live','absent','rebound')):
            a,b=(exercise(d,source,cut,authority,m) for m in ('direct','native-rifl'))
            assert a==b and a[0]==(cut=='after' and authority=='live')
            print(json.dumps([source,cut,authority,a[0]],sort_keys=True))

if __name__=='__main__':main()
