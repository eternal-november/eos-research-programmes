"""Entrant permission and effect receipt are separately checked."""
import sqlite3,subprocess,sys
from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
from bargaining import Offer,solved,tree,continuation

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
from radio_io import Radio

def write_scope(db,can_switch,fee):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        c.execute("update role set entrant=?,fee=?,rev=rev+1",(can_switch,fee))

def consent(db,who,x,benchmark):
    # The owner process cannot operate berth or issue its own rights.
    if who=="C":
        _,u=(tree(x) if benchmark else solved(x))
        yes=int(u[1]>0)
    else:
        assert who=="D"
        yes=int(x.entrant and x.w-x.f>=1)
    with sqlite3.connect(db) as con:
        con.execute("begin immediate")
        con.execute("insert into votes values(?,?,?)",(who,x.p,yes))

def get_vote(db,who,p):
    with sqlite3.connect(db) as c:
        q=c.execute("select yes from votes where actor=? and price=?",(who,p)).fetchone()
    return q is not None and bool(q[0])

def request_vote(db,who,x,exact):
    subprocess.run([sys.executable,'-B',__file__,'vote',str(db),who,*map(str,(x.v,x.w,x.k,x.p,x.f,int(x.entrant),int(exact)))],check=True)
    return get_vote(db,who,x.p)

def read_scope(db):
    with sqlite3.connect(db) as c:
        return c.execute("select rev,entrant,fee from role").fetchone()

def receipt(db):
    with sqlite3.connect(db) as c:
        return c.execute("select route,b,c,d from paid").fetchone()

def settle(db,epoch,p,x,next_action,plant):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        rev,e,f=c.execute("select rev,entrant,fee from role").fetchone()
        opened,=c.execute("select opened from prepare").fetchone()
        if not opened or epoch!=rev:return 'owed'
        if next_action=='entrant' and (not e or x.f!=f or not get_vote(db,'D',p)):return 'owed'
        who,u=continuation(Offer(x.v,x.w,x.k,x.p,x.f,next_action=='entrant'))
        assert who==next_action
        q=c.execute("select route,b,c,d from paid").fetchone()
        if q:return q[0]   # no repeated physical dispatch on this receipt
        assert plant('d' if who=='entrant' else 'c')==('d' if who=='entrant' else 'c')
        c.execute("insert into paid values(?,?,?,?)",(who,*u))
        return who

def live(ch,notice,late_change,exact):
    net=Radio(8);real=subprocess.Popen([HERE/'berth'],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE);calls=[]
    def plant(c):
        calls.append(c);print(c,file=real.stdin,flush=True);return real.stdout.readline().strip()
    try:
        with TemporaryDirectory() as d:
            db=Path(d)/'registry.sqlite'
            with sqlite3.connect(db) as c:
                c.executescript("create table role(rev int,entrant int,fee int);insert into role values(0,0,0);"
                                "create table prepare(opened int);insert into prepare values(0);"
                                "create table paid (route text,b int,c int,d int);create table votes(actor text,price int,yes int);")
            # Old service is an independent native physical crossing, not
            # exchangeable credits. Its radio proof is paid first.
            assert plant('o')=='old'
            assert net.send('.08','A','Far',b'OLD')[:3]==(1,1,b'OLD')
            forecast=tree(ch) if exact else solved(ch)
            assert net.send('.12','B','C',bytes([ch.p]))[:3]==(1,1,bytes([ch.p]))
            willing=request_vote(db,'C',ch,exact)
            answer=b'Y' if willing else b'N'
            assert net.send('.13','C','B',answer)[:3]==(1,1,answer)
            assert willing==(forecast[0]!='quit')
            if willing:
                assert plant('p')=='prepared'
                with sqlite3.connect(db) as c:c.execute("update prepare set opened=1")
            # Runtime grants are issued independently. A public legal design
            # can expect a qualified entrant; the actual delivery can still be late.
            subprocess.run([sys.executable,'-B',__file__,str(db),str(int(ch.entrant)),str(ch.f)],check=True)
            scope=read_scope(db);tag=bytes([scope[0]+32*scope[1]])
            got=net.send('.25','P','B',tag,not notice)
            assert got[0]==1 and (got[2] is None)!=(notice)
            if late_change:
                subprocess.run([sys.executable,'-B',__file__,str(db),'0','0'],check=True)
            if forecast[0]=='quit':
                actual='quit'
            elif got[2] is None:
                actual='owed'
            else:
                epoch=got[2][0]&31
                use_entry=bool(got[2][0]&32)
                current=Offer(ch.v,ch.w,ch.k,ch.p,ch.f,use_entry)
                nxt=(tree(current) if exact else solved(current))[0]
                # Off-path selection after proof changes is evaluated
                # for sunk preparation, not as a new participation choice.
                if nxt=='quit':nxt=continuation(current)[0]
                if nxt=='entrant':
                    assert request_vote(db,'D',current,exact)
                    assert net.send('.29','Private','B',b'Y')[:3]==(1,1,b'Y')
                assert net.send('.32','B','J',b'D' if nxt=='entrant' else b'C')[:3]==(1,1,b'D' if nxt=='entrant' else b'C')
                actual=settle(db,epoch,ch.p,current,nxt,plant)
                if actual in ('entrant','incumbent'):
                    assert settle(db,epoch,ch.p,current,nxt,plant)==actual
            paid=receipt(db)
            assert (paid is not None)==(actual in ('entrant','incumbent'))
            assert net.send('.65','Side','B',b'G')[:3]==(1,1,b'G')
            assert calls.count('o')==1 and calls.count('c')+calls.count('d')==int(paid is not None)
            return actual,paid,tuple(net.tape),tuple(calls)
    finally:
        real.stdin.close();assert real.wait(timeout=3)==0;real.stdout.close();net.close()

def main():
    cases=[
      ('not licensed',Offer(10,13,3,4,0,False),'incumbent'),
      ('uncompensated',Offer(10,13,3,4,0,True),'quit'),
      ('assigned fee',Offer(10,13,3,4,4,True),'entrant'),
      ('protected default',Offer(10,13,3,4,6,True),'incumbent'),
    ]
    n=0
    for (_,x,want),grant,revoked in product(cases,(False,True),(False,True)):
        a=live(x,grant,revoked,False);b=live(x,grant,revoked,True);n+=2
        assert a==b
        assert a[0]==(want if want=='quit' or (grant and not revoked) else 'owed')
        if a[0]=='owed':assert (a[1] is None) and ('p'in a[3])
    print(n,'native cases match the full backward-induction implementation')
    print('old crossing and independent diagnostic are never treated as voluntary concessions')
    print('lost or stale authority leaves prepared physical work unpaid and no replacement settlement')
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='vote':
        v,w,k,p,f,e,m=map(int,sys.argv[4:]);consent(sys.argv[2],sys.argv[3],Offer(v,w,k,p,f,bool(e)),bool(m))
    elif len(sys.argv)>1:write_scope(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
    else:main()
