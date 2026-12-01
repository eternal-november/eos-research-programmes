"""Native geometry and broker, with a supplied episode law for a silent unit."""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from world import R,base,block,edge,walls,xy
from radio_io import Radio

START,DEST=(0,0),(1,0)
EDGE=edge(START,DEST)
X,Y=( (a+b)/2 for a,b in zip(xy(START),xy(DEST)) )
H=Q(1,8)
BOX=('retained footprint',(X-H,X+H,Y-H,Y+H))
KINDS=('clear','retired-occupied','mobile-tube')
SCENES={k:() if k=='clear' else (BOX,) for k in KINDS}
SNAPSHOT={k:(BOX,) if k=='retired-occupied' else () for k in KINDS}
AUTH={
    b'R':('clear','retired-occupied'),
    b'0':('clear','mobile-tube'),
    b'1':('retired-occupied',),
    b'C':('clear',),
}
SHORT=(START,DEST)
PREFIX=b'F\x07\x0c\x01\x00'

@dataclass(frozen=True)
class Model:
    # Stipulated bands, not dynamics deduced from retirement or a radio reply.
    histories:tuple=KINDS
    def apply(self,hears,prior=None):
        possible=self.histories if prior is None else prior
        allowed=AUTH[hears] if hears else self.histories
        return tuple(k for k in possible if k in allowed)

def source_notice(db,style):
    row=db.execute('select mode,retired from source').fetchone()
    k,retired=row
    if style=='none':return None
    if style=='retirement':return b'R' if retired else None
    # Real geometric current observation is only a snapshot, not a future guard.
    if style=='snapshot':return b'1' if block(*SHORT, SNAPSHOT[k],R) else b'0'
    assert style=='certificate'
    # The authoritative episode source certifies its whole interval, not
    # because the radio listener reconstructed the actual hidden mode.
    return b'C' if retired and not block(*SHORT,SCENES[k],R) else None

@cache
def graph_for(k):
    return {u:tuple(v for v in adj if not block(u,v,SCENES[k],R)) for u,adj in base.items()}

@cache
def checked_path(B,limit):
    if not B:return None
    graph={u:tuple(v for v in adj if all(v in graph_for(k)[u] for k in B)) for u,adj in base.items()}
    dads={START:None};queue=deque(((START,0),))
    while queue:
        a,t=queue.popleft()
        if a==DEST:
            ret=[a]
            while dads[ret[-1]] is not None:ret.append(dads[ret[-1]])
            return tuple(ret[::-1])
        if t>=limit:continue
        for v in graph[a]:
            if v not in dads:
                dads[v]=a
                queue.append((v,t+1))
    return None

@cache
def direct_path(B,limit):
    # Independent layered reference. Check physical edges directly in each
    # compatible continuation rather than consulting the composed graph.
    if not B:return None
    layer={START:(START,)}
    for _ in range(limit+1):
        if DEST in layer:return layer[DEST]
        updated={}
        for u,p in layer.items():
            for v in base[u]:
                if any(block(u,v,SCENES[k],R) for k in B):continue
                candidate=(*p,v)
                if v not in updated or candidate<updated[v]:updated[v]=candidate
        layer=updated
    return None

def send(r,t,src,dst,expected,miss):
    tx,rx,data,*_=r.send(t,src,dst,expected,miss)
    assert tx==1 and rx==int(not miss)
    assert data==(None if miss else expected)
    return data

def native(root,k,style,lost,archive_loss,limit,prior,ordinary,refresh=None):
    radio=Radio(6)
    try:
        with sqlite3.connect(root/'plant.db') as db:
            db.executescript('''
              create table source(mode text,retired int);
              create table actual_status(k text primary key,value blob);
              create table position(x int,y int);
              insert into position values(0,0);
              create table step(t int primary key,x int,y int);
              create table receipt(k text primary key,body blob,cut int);
            ''')
            # Exact older result exists before the failure. Only actual
            # retained delivery makes a copy available after loss.
            measured=block(*SHORT,walls+((BOX,) if prior else ()),R)
            assert measured==prior
            exact=PREFIX+bytes([int(measured)])
            db.execute("insert into receipt values ('actual old result',?,0)",(exact,))
            copy=send(radio,'.0625','A','J',exact,archive_loss)
            if copy:db.execute("insert into receipt values ('retained copy',?,0)",(copy,))
            db.execute('insert into source values(?,?)',(k,int(k!='mobile-tube')))
            physical_notice=source_notice(db,style)
            obs=send(radio,'1.25','P','J',physical_notice,lost) if physical_notice is not None else None
            B=Model().apply(obs)
            assert k in B
            if obs:db.execute("insert into actual_status values('observed',?)",(obs,))
            # Independent non-route duty continues even on the held branch.
            d=send(radio,'1.5','B','Far',b'D',False)
            db.execute("insert into receipt values ('independent diagnostic',?,1)",(d,))
            if refresh is not None:
                rnote=source_notice(db,'retirement')
                arrived=send(radio,'2.5','P','J',rnote,refresh) if rnote else None
                if arrived:db.execute("insert into actual_status values('later certified',?)",(arrived,))
                B=Model().apply(arrived,B)
                assert k in B
            path=(direct_path if ordinary else checked_path)(B,limit)
            dist=len(path)-1 if path else None
            if path:
                wall=walls+SCENES[k]
                for at,pt in enumerate(path[1:],1):
                    old=tuple(db.execute('select x,y from position').fetchone())
                    assert pt in base[old] and not block(old,pt,wall,R)
                    db.execute('insert into step values(?,?,?)',(at,*pt))
                    db.execute('update position set x=?,y=?',pt)
                assert tuple(db.execute('select x,y from position').fetchone())==DEST
                db.execute("insert into receipt values ('survey',?,?)",(b'S',dist))
                # The current registered archive holder, not the absent
                # originating robot, can publish the same exact result.
                durable=db.execute("select body from receipt where k='retained copy'").fetchone()
                if durable:
                    report=send(radio,str((3.625 if refresh is not None else 2.625)+dist),'J','Surface2',durable[0],False)
                    db.execute("insert into receipt values ('routed old result',?,?)",(report,dist))
            names={r[0] for r in db.execute('select k from receipt')}
            held_routed=db.execute("select body from receipt where k='routed old result'").fetchone()
            if held_routed:assert held_routed==(exact,)
            return dist,bool(held_routed),'survey' in names,'independent diagnostic' in names,obs,held_routed
    finally:radio.close()

def main():
    for k in KINDS:
        before={(a,b) for a,v in base.items() for b in v}
        after={(a,b) for a,v in graph_for(k).items() for b in v}
        assert {edge(*e) for e in before-after}==(set() if k=='clear' else {EDGE})
    for B in ((k,) for k in KINDS):
        assert len(checked_path(B,32))-1==(1 if B==('clear',) else 29)
    # A genuine clean instantaneous read is observationally ambiguous;
    # unresolved retirement and a held wreck are different propositions.
    assert Model().apply(b'0')==('clear','mobile-tube')
    assert Model().apply(b'R')==('clear','retired-occupied')
    assert checked_path(Model().apply(b'0'),28) is None
    assert checked_path(Model().apply(b'R'),28) is None
    count=full=diag=0
    archive_pairs={}
    for k,style,lost,archive,limit,prior in product(KINDS,('none','retirement','snapshot','certificate'),
                                                (False,True),(False,True),(28,29),(False,True)):
        with TemporaryDirectory() as d:
            root=Path(d)
            one,two=(root/x for x in ('one','two'))
            one.mkdir();two.mkdir()
            left=native(one,k,style,lost,archive,limit,prior,False)
            right=native(two,k,style,lost,archive,limit,prior,True)
            assert left==right,(k,style,lost,archive,limit,left,right)
            want=1 if style=='certificate' and k=='clear' and not lost else 29 if limit==29 else None
            assert left[:4]==(want,want is not None and not archive,want is not None,True)
            count+=1
            full+=left[1] and left[2]
            diag+=left[3]
            # Observed post-loss law and physical continuation unchanged.
            archive_pairs.setdefault((k,style,lost,archive,limit),{})[prior]=left
    for (_,_,_,erased,_), alternatives in archive_pairs.items():
        before,after=(alternatives[x] for x in (False,True))
        assert before[:-1]==after[:-1]
        if erased or before[0] is None:assert before[-1]==after[-1] is None
        else:assert before[-1]!=after[-1]
    assert (count,full,diag)==(192,50,192)
    print(f'{count} paired native traces; {full} meet both mission duties; {diag} serve the independent diagnostic')
    print('29 moves suffice across silent futures; the 28-move bound needs actual interval clearance')
    print('verified endpoint retirement and a clear current scan each fail to discharge the physical footprint')
    print('completed results require a previously received copy; a survey alone is not exact original service')
    known=Model()
    already_retired=known.apply(b'R')
    clear_snapshot=known.apply(b'0')
    union=lambda B:tuple((u,v) for u,n in base.items() for v in n if any(v not in graph_for(k)[u] for k in B))
    assert union(already_retired)==union(clear_snapshot) and len(union(already_retired))==2
    assert checked_path(known.apply(b'R',already_retired),28) is None
    assert checked_path(known.apply(b'R',clear_snapshot),28)==SHORT
    replayed=0
    for style,erased,limit in product(('retirement','snapshot'),(False,True),(28,29)):
        with TemporaryDirectory() as d:
            left,right=(Path(d)/x for x in ('left','right'))
            left.mkdir();right.mkdir()
            a=native(left,'clear',style,False,False,limit,False,False,refresh=erased)
            b=native(right,'clear',style,False,False,limit,False,True,refresh=erased)
            assert a==b
            yes=style=='snapshot' and not erased
            assert a[0]==(1 if yes else 29 if limit==29 else None)
            replayed+=1
    print(f'{replayed} paired follow-ups: equal current blocked-edge summaries need not survive the same later retirement notice')

if __name__=='__main__':main()
