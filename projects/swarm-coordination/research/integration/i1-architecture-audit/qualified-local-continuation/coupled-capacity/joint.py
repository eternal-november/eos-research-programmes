"""Two captured ports meet at a real changing cable-limit guard."""
from itertools import product
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sqlite3,sys
HERE=Path(__file__).resolve().parent
P=HERE/'parent'
sys.path[:0]=[str(P),str(P/'radio_source')]
from kernel import image,Direct,choose
from episode import Cursor,serialized
from radio_io import Radio

Q=F(3,4)
SLOTS=tuple(map(F,('3/4','1','5/4','3/2','7/4','2','5/2','3')))

def issue(db,side,revoke):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        if revoke:c.execute("update rule set epoch=epoch+1,live=0")
        else:c.execute("update rule set epoch=epoch+1,arm=?,live=1",(side,))

def snapshot(db):
    with sqlite3.connect(db) as c:return c.execute("select * from rule").fetchone()

def act(img,direct,g,obs):
    c=Direct() if direct else Cursor.load(serialized(img.scope,img.nodes),img.digest)
    return c,choose(c,g,obs)

def complete(c,res):
    c.cross(3,('actually-finished',res));assert c.action(3)=='diagnostic'
def diagnostic(c):
    c.cross(4,('G',True));assert c.action(4)=='done'

def coords(sign,qualified,t):
    a=min(F(1),t)
    if t<=Q:b=6+t-min(F(1,2),2*t)
    elif not qualified:b=6+min(t,F(1))-F(1,2)
    elif sign==0:b=F(25,4)-(t-Q)
    else:b=min(F(8),F(25,4)+(t-Q))
    return a,b

def earliest(sign,qualified,limit):
    if sign==0:return Q
    if not qualified:return None
    return 1+F(13,2)-limit

def run(img,role,wind,limit,expires,eligible,stale,how,direct):
    rf=Radio(4)
    a=subprocess.Popen([P/'berth'/'berth'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    b=subprocess.Popen([HERE/'cap_plant',('plus','minus')[wind],'6.5'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    result=[];calls=[]
    def step(target,cmd):
        print(cmd,file=target.stdin,flush=True)
        z=target.stdout.readline().strip()
        assert z;calls.append((target==a,cmd,z));return z
    def drive(q,coord):
        x,y=coord
        r=tuple(map(float,step(b,'p '+' '.join(map(str,map(float,(q,x,y))))).split()))
        assert r[:3]==tuple(map(float,(q,x,y)))
        return F(r[5]).limit_denominator(4096)
    def plant_limit(limit):
        return step(b,'l '+str(float(limit)))
    try:
        with TemporaryDirectory() as d:
            db=Path(d)/'berth'
            with sqlite3.connect(db) as c:
                c.executescript("create table rule(epoch int,arm int,live int);insert into rule values(0,-1,0);"
                                "create table settled(name text,at text);")
            args=[sys.executable,'-B',__file__,str(db),str(role)]
            subprocess.run(args+['0'],check=True)
            initial=snapshot(db)[0]
            assert step(a,'o')=='old'
            assert rf.send('.025','A','Far',b'OLD')[:3]==(1,1,b'OLD')
            assert step(a,'p')=='prepared'
            assert rf.send('.05','Private','J',b'EE')[:3]==(1,1,b'EE')
            sample=drive(F(1,8),coords(None,False,F(1,8)))
            drive(F(1,4),coords(None,False,F(1,4)))
            length=drive(Q,coords(None,False,Q))
            assert sample in (F(23,4),F(25,4))
            if not eligible:sample=F(6)
            gauge=0 if sample<6 else 1 if sample>6 else None
            for t,dat in (('.70',bytes([role])),('.71',b'?' if gauge is None else bytes([gauge]))):
                assert rf.send(t,'P','B',dat,True)[0:3]==(1,0,None)
            # Independently qualified ports; each uses installed local
            # branch selection without the lost remote message.
            rx,ur=act(img,direct,True,None)
            gx,ug=act(img,direct,True,None)
            assert ur==ug=='delegate'
            lwr,wr=act(img,direct,False,snapshot(db)[1]);lgg,gg=act(img,direct,False,gauge)
            assert wr=='take'+str(role)
            assert gg==('decline' if gauge is None else 'take'+str(gauge))
            chosen_g=None if gauge is None else int(gg[-1])
            released=None;last=Q;blocked=False;known_scope=not stale
            if stale:subprocess.run(args+['1'],check=True)
            for t in SLOTS:
                if t>Q:
                    length=drive(t,coords(chosen_g,chosen_g is not None,t))
                if t>expires or released is not None:continue
                if how=='isolated':
                    # Both operators locally check their own permission,
                    # but their composition may violate the cable limit.
                    candidate=t==Q
                else:
                    candidate=length<=limit
                if not candidate:continue
                with sqlite3.connect(db) as c:
                    c.execute("begin immediate")
                    epoch,s,l=c.execute("select * from rule").fetchone()
                    if not (epoch==initial and s==role and l):continue
                    if how=='joined' and not direct and length>limit:continue
                    p=plant_limit(limit)
                    if p=='blocked':
                        assert how=='isolated';blocked=True;continue
                    assert p=='applied'
                    assert step(a,('c','d')[role])==('c','d')[role]
                    c.execute("insert into settled values('W',?)",(str(t),))
                    released=t
            # Only actual independent G and actual effects are scored.
            for c,v in ((rx,role if released is not None else None),
                         (lwr,role if released is not None else None),(gx,chosen_g),(lgg,chosen_g)):
                complete(c,v)
            assert rf.send('3.25','Side','Far',b'G')[:3]==(1,1,b'G')
            for c in (rx,lwr,gx,lgg):diagnostic(c)
            with sqlite3.connect(db) as c:
                rec=c.execute("select * from settled").fetchall()
            assert rec==([] if released is None else [('W',str(released))])
            return released,chosen_g,blocked,tuple(rf.tape),tuple(calls)
    finally:
        for p in (a,b):p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close()
        rf.close()

def main():
    img=image();n=0;diagnostic=0
    for role,wind,limit,expires,local,stale in product(range(2),range(2),(F(6),F(25,4)),
                                     (F(5,4),F(3,2)),(False,True),(False,True)):
        a=run(img,role,wind,limit,expires,local,stale,'joined',False)
        b=run(img,role,wind,limit,expires,local,stale,'joined',True)
        assert a==b
        want=earliest(wind,local,limit)
        assert a[0]==(want if want is not None and want<=expires and not stale else None)
        assert a[1]==(wind if local else None)
        if not stale:
            wrong=run(img,role,wind,limit,expires,local,False,'isolated',False)
            assert wrong[2]==bool(wind)
            diagnostic+=1
        n+=2
    print(img.digest,'same local image at both ports')
    print(n,'matched guarded native traces;',diagnostic,'individual-pass controls with enforced physical safety')
    print('in one winding release is immediate; in the other old motion fixes its exact earliest cut')
    print('expired or stale release does not erase prior crossing/traverse or claim extra work')
if __name__=='__main__':
    if len(sys.argv)>1:issue(sys.argv[1],int(sys.argv[2]),bool(int(sys.argv[3])))
    else:main()
