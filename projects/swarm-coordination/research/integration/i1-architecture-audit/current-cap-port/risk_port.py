"""Apply the pinned effect port to raw paired-risk atoms, not a picked move."""
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import ast, sqlite3, subprocess,sys
# Paths designate explicit supporting source trees, not an oracle.
BROKER=Path(sys.argv[1]).resolve()
COMMON=Path(sys.argv[2]).resolve()
sys.path[:0]=[str(COMMON),str(BROKER)]
from radio_io import Radio
from runtime import ContextualPort,export
from stack import Duty,Outcome,Proof
ROOT=Path(__file__).resolve().parent

def blob(b):
    return sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()

delta_src=(COMMON/'live_amendment.py').read_bytes()
assert blob(delta_src)=='367da7dd90ec969a1ff740ecfe467effd574e20c'
ns={'dataclass':dataclass}
exec(compile(ast.Module([n for n in ast.parse(delta_src).body
                        if getattr(n,'name','') in ('Row','obstruction','delta')],[]),
             'pinned-amendment-operators','exec'),ns)
ROW,DELTA=ns['Row'],ns['delta']

W=tuple(product((0,1),repeat=2))
LAWS=(0,1)
ACTIONS=('continue','retreat')
BASE=Q(1,2);TIGHT=Q(1,3)
POLICY=('old-ramp',24,'retreat-limit',12,'stop',16,'step',2)
def before(a,k):return min(24,2*k) if a else 0

def move(a,x,cmd):
    if not a:return 0
    if cmd=='continue':return min(24,x+2)
    if cmd=='retreat':return max(12,x-2)
    raise AssertionError(cmd)

def own_right(b,data):
    if data is None:return 24 if b else 0
    return 24 if data[0]==b else -24

def service(a,b,x,y):return (80+y-x>=92 if a==b else 80+y-x<=68)

@dataclass(frozen=True)
class Atom:
    mass:Q
    old:bool
    new:bool
    safe:bool

def raw_model(e,cut,action):
    # Pinned counterfactual law. The actual local observation checks
    # membership separately and is never copied across hidden worlds.
    rows={}
    for a,b in W:
        x=before(a,cut)
        y=own_right(b,None if b==e else bytes([a]))
        safe=True
        for k in range(cut+1,17):
            x1=move(a,x,action)
            y1=max(-2*(k-4),min(2*(k-4),y))
            safe&=abs(x-x1)<=2 and 16<=80+y1-x1<=144
            x=x1
        rows[a,b]=Atom(Q(1,4),a==0 and b==e,not service(a,b,x,y),safe)
    return rows

def aggregate(rows):
    # Computes the original union on identical atoms; no input already
    # supplies a verdict. The purpose is reusable across policy sources.
    if set(rows)!=set(W) or sum(v.mass for v in rows.values())!=1 or any(v.mass<0 for v in rows.values()):
        raise ValueError('invalid probability support')
    return sum(v.mass for v in rows.values() if v.old or v.new), all(v.safe for v in rows.values())

class Device:
    def __init__(self,rail):self.p=rail
    def tick(self,x,y):
        print(x,y,file=self.p.stdin,flush=True)
        tag,u,v=self.p.stdout.readline().split()
        assert tag=='cut'
        return int(u),int(v)

class Effect:
    """The cut owns the actual first command and its receipt."""
    def __init__(self,c,a,pose,send):
        self.c,self.a,self.pose,self.send=c,a,pose,send
        self.selected=None

    @contextmanager
    def effect_boundary(self):
        # The fixture serializes the selected first physical command
        # with the local scope and pose. This is not crash-atomic across
        # independently durable real actuators.
        assert not self.c.in_transaction
        self.c.execute("begin immediate")
        try:
            yield
            self.c.commit()
        except BaseException:
            self.c.rollback();raise

    def context(self,cut):
        # One committed local observation; family law explains any
        # local view. Fail closed on wrong pose or a suppressed side duty.
        assert self.c.in_transaction
        epoch,cap_units,issuer=self.c.execute("select epoch,cap,issuer from scope order by epoch desc limit 1").fetchone()
        assert issuer in ('initial','safety-office')
        cap=Q(cap_units,12)
        trusted=self.pose==before(self.a,cut)
        actual_side=self.c.execute("select k from delivered where key='older-radio'").fetchone()
        side=actual_side[0] if actual_side else None
        duty=Duty('formation-risk','same-law-union',16)
        result={}
        for action in ACTIONS:
            family={}
            for e in LAWS:
                mass,safe=aggregate(raw_model(e,cut,action))
                value=Proof(duty.subject,duty.kind,(e,mass,cap,cut,epoch)) if trusted and mass<=cap else None
                family[e]=Outcome(16,safe and trusted,side,value)
            result[action]=family
        return export((epoch,cap_units,issuer),duty,cut,6,LAWS,result,ROW,
                      {a:(POLICY,a) for a in ACTIONS})

    def acted(self,command,cut,status,used_epoch):
        assert self.c.in_transaction
        post=self.send(move(self.a,self.pose,command))
        self.c.execute("insert into decision values(?,?,?,?,?,?)",
                       (cut,status,command,self.pose,post[0],used_epoch))
        self.selected=command
        return post

    def execute(self,now,action,cut):
        got=self.c.execute("select epoch,cap,issuer from scope order by epoch desc limit 1").fetchone()
        assert got==now.revision
        return self.acted(action,cut,'certified',now.revision[0])

    def independent(self,now,cut):
        return self.acted('retreat',cut,'pending',now.revision[0])

def record_received(c,q,issuer,message):
    if message is None:return False
    if message!=b'T' or issuer!='safety-office':
        c.execute("insert into decoded values(?,?)",(q,'unqualified'))
        c.commit()
        return False
    c.execute("insert into decoded values(?,?)",(q,'cap-1/3'))
    c.execute("insert into scope values(1,4,?)",(issuer,))
    c.commit()
    return True

def old_receipt(blocked):
    tape=''.join(f"0 {2*k if k<=4 else max(0,16-2*k)}\n" for k in range(1,17))
    out=subprocess.check_output((str(ROOT/'rail'),'4' if blocked else '-32'),input=tape,text=True)
    tag,_,y,denials=out.splitlines()[-1].split();assert tag=='done'
    return int(y),int(denials)

def drive(e,a,b,q,mode):
    r=Radio(1)
    p=subprocess.Popen((str(ROOT/'rail'),'-32'),stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    board=Device(p)
    prior=old_receipt(a==0 and b==e)
    x=y=v=0
    try:
        with TemporaryDirectory() as tmp,sqlite3.connect(Path(tmp)/'current.db') as c:
            c.executescript("""
            create table scope(epoch int primary key,cap int,issuer text);
            insert into scope values(0,6,'initial');
            create table decoded(k int,body text);
            create table receipt(endpoint int,denied int);
            create trigger no_rewrite before update on receipt begin select raise(abort,'immutable');end;
            create trigger no_removal before delete on receipt begin select raise(abort,'immutable');end;
            create table delivered(key text primary key,k int);
            create table decision(cut int,status text,cmd text,from_x int,to_x int, used_epoch int);
            """)
            c.execute('insert into receipt values(?,?)',prior);c.commit()
            for k in range(1,q+1):
                x,y=board.tick(before(a,k),max(-2*max(0,k-4),min(2*max(0,k-4),v)))
                if k==4:
                    got=r.send("1.25","C","J",bytes([a]),b==e)[2]
                    v=own_right(b,got)
                if k==6:
                    assert r.send("1.375","J","Side",b"O")[2]==b"O"
                    c.execute("insert into delivered values('older-radio',6)");c.commit()
            def right_at(k):return max(-2*(k-4),min(2*(k-4),v))
            adapter=Effect(c,a,x,lambda ax:board.tick(ax,right_at(q+1)))
            port=ContextualPort(adapter,DELTA,same_histories=lambda old,new:set(LAWS))
            with adapter.effect_boundary():
                prepared=port.plan(adapter.context(q),q)
            assert prepared.action=='continue'
            radio_issuer='Private' if mode=='wrong-issuer' else 'Surface2'
            recv=r.send(str(1+q/16),radio_issuer,"A",b"T",mode=='lost')[2]
            admitted=record_received(c,q,'safety-office' if radio_issuer=='Surface2' else 'other',recv)
            # Negative S12 control: real packet, real parsing, same new
            # recorded context, but incorrectly bypass recertification.
            if mode=='ignored':
                assert admitted
                with adapter.effect_boundary():
                    x,y=adapter.acted(prepared.action,q,'ignored',prepared.ctx.revision[0])
                decision='ignored'
            else:
                (x,y),decision,_=port.run(prepared,q)
            for k in range(q+2,17):x,y=board.tick(move(a,x,adapter.selected),right_at(k))
            tag,u,f,rejected=p.stdout.readline().split()
            assert (tag,int(u),int(f),int(rejected))==('done',x,y,0)
            assert c.execute("select * from receipt").fetchall()==[prior]
            assert r.send("2.04","B","Far",b"G")[2]==b"G"
            row,=c.execute("select cut,status,cmd,from_x,to_x,used_epoch from decision").fetchall()
            assert row[0]==q and row[3]==before(a,q)
            assert row[5]==int(admitted and mode!='ignored')
            assert c.execute("select body from decoded").fetchall()==(
                [] if mode=='lost' else [('unqualified',)] if mode=='wrong-issuer' else [('cap-1/3',)])
            return decision,bool(prior[0]),not service(a,b,x,y),admitted
    finally:
        r.close();p.stdin.close();assert p.wait(timeout=4)==0

def main():
    done=0
    for q,mode in product((7,11,12,15),('normal','ignored','lost','wrong-issuer')):
        for e in LAWS:
            simulations=[drive(e,a,b,q,mode) for a,b in W]
            want=('ignored' if mode=='ignored' else 'continue' if mode!='normal' else
                  'retreat' if q<=11 else None)
            assert all(d==want and scoped==(mode in ('normal','ignored')) for d,o,n,scoped in simulations)
            risk=Q(sum(o or n for d,o,n,s in simulations),4)
            assert risk==(Q(1,4) if want=='retreat' else Q(1,2))
            done+=len(simulations)
    print(done,"installed effect-port runs: parsed cap, available pose, selected response and actual first move")
    print("same received/comprehended cap: prepared-only ablation stays at 1/2; recertified retreat reaches 1/4 at 27/16")
if __name__=='__main__':main()
