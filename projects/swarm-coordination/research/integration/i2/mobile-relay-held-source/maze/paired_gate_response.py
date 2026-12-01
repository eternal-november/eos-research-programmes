"""Source-grounded R3b response pairing under an old maintenance appointment."""
from world import *
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,sys
from contextlib import nullcontext
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from radio_io import Radio

S=(1,1); G=((2,2),(1,2)); D=7
P=(((0,0),(0,1)),((0,2),(0,3)))
ALL=frozenset(P)
COST=Q(1,4)  # treatment is paid only on actual issue in this model
RESERVE=Q(1,16)  # fixed subjective qualification cost of targetable preparation

def shortest(a,b,closed=ALL):
    d=distances(b,closed); path=[a]
    while a!=b:
        a=min(v for v in base[a] if edge(a,v) not in closed and d.get(v,999)==d[a]-1)
        path.append(a)
    return tuple(path)

def ordered(g,want,closed):
    sites=tuple(P[i] for i in range(2) if (want>>i)&1)
    best=None
    for sampled in product(*sites):
        stops=(S,*sampled,g)
        parts=tuple(shortest(a,b,closed) for a,b in zip(stops,stops[1:]))
        path=(S,)+tuple(p for part in parts for p in part[1:])
        if best is None or (len(path),path)<(len(best),best):best=path
    return best

def direct_size(g,want,removed):
    # Independent shortest path with visit order built into a clock-free graph.
    sites=tuple(P[i] for i in range(2) if (want>>i)&1)
    states={(S,int(bool(sites) and S in sites[0]))}
    for cut in range(25):
        if (g,len(sites)) in states:return cut
        out=set()
        for p,read in states:
            for q in base[p]:
                if edge(p,q) not in removed:
                    out.add((q,read+int(read<len(sites) and q in sites[read])))
        states=out
    return None

def scan(q,site,scene):
    u,v=map(xy,P[site]); mid=tuple((x+y)/2 for x,y in zip(u,v))
    if sum((x-y)**2 for x,y in zip(xy(q),mid))>Q(25,16):return None
    value=ray(q,mid,scene)[1]
    assert value in (None,panel(P[site])[0])
    return int(value is not None)

def scene(db):
    z=db.execute('select site,closed from pose order by site').fetchall()
    return walls+tuple(panel(P[i]) for i,c in z if c)

def run(berth,want,basebit,response,arm,lose=False,expired=False,renewed=False,deploy=False,binding=None,second_report=None,charged_earlier=None):
    assert second_report is None or charged_earlier is None
    old_charged=None
    assert (binding is None) == (response is not None)
    path=ordered(G[berth],want,ALL)
    if len(path)-1>D:return None
    radio=Radio(5)
    try:
        with TemporaryDirectory() as w,sqlite3.connect(Path(w)/'law.db') as c:
            c.executescript("""
              create table pose(site integer primary key, closed integer not null);
              create table recorder(site integer primary key, bit integer, moment integer);
              create table authority(epoch int);
              insert into authority values(2);
              create table effects(epoch integer not null, k int, command blob);
              create table settlement(what text primary key, bytes blob);
              create trigger authorized_arm before insert on effects
                when new.epoch != (select epoch from authority)
                begin select raise(abort,'retired actuation right');end;
            """)
            c.executemany('insert into pose values (?,?)',((0,basebit),(1,basebit)))
            local_epoch=2
            moved=prefired=0
            # Both test-arm plans reserve the same possible actuation cut.
            # With only the first view, read before any command; only the
            # second view is postponed until after the experiment command.
            for cut in range(D+1):
                q=path[min(cut,len(path)-1)]
                if cut>0:
                    last=path[min(cut-1,len(path)-1)]
                    assert not block(last,q,scene(c),R)
                    moved+=last!=q
                if cut==2:
                    if expired:
                        c.execute('update authority set epoch=3')
                        if renewed:
                            assert radio.send('1.25','A','Private',b'3')[2]==b'3'
                            local_epoch=3
                    previous=c.execute('select bit from recorder where site=0').fetchone()
                    # In calibration, arm is fixed before action; in the
                    # deployment control it may consume the actually earned cue.
                    attempt=arm if arm!='targeted' else previous==(1,)
                    supply=binding(previous) if binding else nullcontext((response,attempt))
                    with supply as (chosen_response,apply):
                        packet=(b'II' if charged_earlier is not None else b'I') if apply else b'N'
                        observed=radio.send('2','C','Private',packet,lose)[2]
                        c.commit() # Prior sensor record and changed authority survive a refused effect.
                        if observed:
                            try:
                                with c:
                                    c.execute('insert into effects values (?,2,?)',(local_epoch,observed))
                                    if observed in (b'I',b'II'):
                                        c.execute('update pose set closed=(closed+?)%2 where site=1',(chosen_response,))
                            except sqlite3.IntegrityError:
                                assert expired and not renewed
                            else:prefired=int(observed in (b'I',b'II'))
                    if charged_earlier is not None:
                        assert not lose and not expired
                        shared=charged_earlier() if callable(charged_earlier) else charged_earlier
                        result=radio.send('2.5','C' if shared else 'A','Surface2',b'OLD!')
                        old_charged=result[2]==b'OLD!'
                        assert (bool(result[0]),bool(result[1]),old_charged)==(not(prefired and shared),)*3
                        if old_charged:
                            c.execute("insert into settlement values('old charged report',x'4f4c4421')")
                for i in range(2):
                    if not (want>>i)&1 or (i==0 and cut>=2) or (i==1 and cut<=2):continue
                    view=scan(q,i,scene(c))
                    if view is not None:
                        c.execute('insert or ignore into recorder values (?,?,?)',(i,view,cut))
            assert moved==len(path)-1 and path[-1]==G[berth]
            bits=c.execute('select site,bit,moment from recorder order by site').fetchall()
            assert len(bits)==want.bit_count(),(berth,want,path,bits)
            if bits:
                assert all((t<2 if i==0 else t>2) for i,_,t in bits)
                packet=bytes([sum(1<<i for i,bit,_ in bits if bit)])
            else:packet=None
            assert radio.send('7.0625','Side','A',b'DIAG')[2]==b'DIAG'
            assert radio.send('7.125','B','Far',b'MAINT')[2]==b'MAINT'
            c.execute("insert into settlement values('diagnostic',x'44494147')")
            c.execute("insert into settlement values('old meeting',x'4d41494e54')")
            o=radio.send('7.25','J','A',packet)[2] if packet is not None else None
            assert o==packet
            final,=c.execute('select closed from pose where site=1').fetchone()
            assert final==basebit^(prefired*chosen_response)
            assert c.execute('select count(*) from settlement').fetchone()==(2+int(bool(old_charged)),)
            if (expired and not renewed) or lose:assert c.execute('select count(*) from effects').fetchone()==(0,)
            older=None
            if second_report is not None:
                # An independently owed earlier report on the same trial. It
                # can fail after the optional actuator decision without making
                # its realized result available to that decision.
                got=radio.send('7.5','C','Surface2',b'K',not second_report)[2]
                older=got==b'K'
                assert older==second_report
                if older:c.execute("insert into settlement values('earlier carried report',x'4b')")
            if deploy:
                # Another carrier owns a pre-existing survey at the entrance
                # when the timed release begins at cut 8, after the scout leaves.
                origin,exit=P[1]
                gate=scan(origin,1,scene(c));assert gate in (0,1)
                d=distances(exit,frozenset({P[1]}) if gate else ())[origin]
                assert d==(5 if gate else 1) and gate==final
                live=False
                if d<=4:
                    path=shortest(origin,exit,frozenset())
                    assert len(path)-1==1 and not block(origin,exit,scene(c),R)
                    live=radio.send('9.125','B','Surface2',b'Q')[2]==b'Q'
                    assert live
                    c.execute("insert into settlement values('existing deployment report',x'51')")
                assert live==(final==0)
            base=bytes(x for _,x,_ in bits),prefired,final
            if charged_earlier is not None:return (*base,old_charged)
            return base if second_report is None else (*base,older)
    finally:radio.close()

def frequency(results):
    return {k:Q(results.count(k),len(results)) for k in results}

def main():
    for berth,want,omit in product(range(2),range(4),(frozenset(),ALL)):
        assert len(ordered(G[berth],want,omit))-1==direct_size(G[berth],want,omit)
    assert len(ordered(G[0],3,frozenset()))-1==8
    assert len(ordered(G[1],3,ALL))-1==7
    o={}
    for berth,view,u,m,a in product(range(2),range(4),range(2),range(2),range(2)):
        o[berth,view,u,m,a]=run(berth,view,u,m,a)
    for berth,view in product(range(2),range(4)):
        if berth==0 and view==3:
            assert o[berth,view,0,0,0] is None
            continue
        for a in range(2):
            lo,hi=(frequency([o[berth,view,u,m,a][0] for u in range(2)]) for m in range(2))
            assert (lo==hi)==(view!=3 or a==0)
    assert all(run(1,3,1,1,1,lose,ret)==(bytes([1,1]),0,1)
               for lose,ret in ((True,False),(False,True),(True,True)))
    def e(mode,renew):
        # 4 equally weighted latent rows per fair prestate. The subset with
        # sufficient authority responds in half its rows in both models.
        observations=[]; responders=[]
        for u,(valid,z) in product(range(2),((0,0),(0,1),(1,0),(1,1))):
            m=z if valid else mode
            observations.append(run(1,3,u,m,1,expired=not valid,renewed=renew))
            responders.append(m)
        return frequency(observations),Q(sum(responders),len(responders))
    le,low=e(0,False);he,high=e(1,False)
    assert le==he and (low,high)==(Q(1,4),Q(3,4))
    le,low=e(0,True);he,high=e(1,True)
    assert le!=he
    for law,theta in ((le,low),(he,high)):
        assert sum(pr for (bits,act,y),pr in law.items() if act and bits[0]!=bits[1])==theta
    for m in range(2):
        results=[run(1,3,u,m,'targeted',deploy=True) for u in range(2)]
        loss=sum(Q(y)+COST*a for _,a,y in results)/2+RESERVE
        assert loss==Q(1,2)*(1-m+COST)+RESERVE
    for theta in map(lambda i:Q(i,64),range(65)):
        def value(a):
            return sum((Q(u^(a[u]*m))+COST*a[u])*(theta if m else 1-theta)/2
                       for u,m in product((0,1),repeat=2))
        choices=tuple(product((0,1),repeat=2))
        exact=min(Q(1,2),RESERVE+min(map(value,choices)))
        assert exact==min(Q(1,2),Q(1,2)*(1-theta+COST)+RESERVE)
    # An unstable precursor destroys individual counterfactual attribution
    # even when random assignment identifies both conditional mean losses.
    stable=tuple((u,x,x) for u,x in product(range(2),repeat=2))
    opposite=tuple((u,x,1-x) for u,x in product(range(2),repeat=2))
    for arm in (0,1):
        assert frequency([(r[0],r[1+arm]) for r in stable])==frequency(
            [(r[0],r[1+arm]) for r in opposite])
    assert [Q(sum(y0 and not y1 for _,y0,y1 in rows),len(rows))
            for rows in (stable,opposite)]==[0,Q(1,2)]
    print('four exact-law cohorts: after-capture authority selection leaves response in [1/4, 3/4]')
    print('prequalified renewal identifies both laws without deleting old service')
    print(sum(r is not None for r in o.values()),'native paired and one-view calibrations with old appointment and diagnostic')
    print('fixed-arm gate marginals tie; lawful treated pre/post pairs distinguish the response')
    print('lost or retired arm preserves both old duties and cannot count as treatment')
    print('targeted preparation beats no arm iff response probability exceeds 3/8')
    print('actual pre-released action changes whether an older report crosses the gate by its deadline')
if __name__=='__main__':main()
