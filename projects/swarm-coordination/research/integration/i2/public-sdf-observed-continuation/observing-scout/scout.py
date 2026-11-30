"""A source that observes rather than repeats; a failed crossing may not relabel the cue."""
from functools import lru_cache
from itertools import combinations, product
from decimal import Decimal
from replay import Pipe, HERE
from routing import A,B,attainable
from source import *
from no_cue import check as no_cue
from planning import bfs, pairs

SCOUT_HOME=(2,5)
SCOUT=(2,6)
APPROACH=edge((2,6),(3,6))
TARGETS=(*PANELS,APPROACH)
MODES=tuple(frozenset(s) for s in ((PANELS[0],),(PANELS[1],),(APPROACH,),()))
NOMINAL=(0,1)
WIDER=(0,1,2,3)
R2=Q(225,4)

def raw(p,mode,targets=TARGETS):
    return tuple(panel_hit(p,e,MODES[mode]) for e in targets)

def encode(bits,scope):
    # Explicit source audit: narrow protocol measures only the east sentinel
    # edge. Widened capture *physically* adds the approach beam; no oracle
    # field, mode label, or closure report from the test harness enters A.
    assert scope in ('narrow','wide','turn')
    out=bits[1:2] if scope=='narrow' else bits[1:]
    if scope=='turn': out=(any(out),)
    assert all(type(i) is bool for i in out)
    return bytes((0x30+sum((1<<k)*v for k,v in enumerate(out)),))

def radio_path(p,q,scene):
    return (sum((a-b)**2 for a,b in zip(xy(p),xy(q)))<=R2
            and not block(p,q,walls+tuple(panel(e) for e in sorted(scene)),Q(0)))

def triple(prev,nxt,scene):
    for a,b in zip(prev,nxt):
        if b not in near(a) or block(a,b,walls+tuple(panel(e) for e in sorted(scene)),R):
            return False
    return all(closest2(prev[i],nxt[i],prev[j],nxt[j])>(2*R)**2
               for i,j in combinations(range(3),2))

def dock(a,scenes):
    return a in base[B] and all(edge(B,a) not in M for M in scenes)

@lru_cache(None)
def initial(cell,h=3):
    scenes=tuple(MODES[i] for i in cell)
    # A moving first three cuts, B is the custody holder and the scout
    # yields to its safe parking cell on cut 1 in all histories.
    def nexts(node):
        a,c,t=node
        if t==h:return ()
        return tuple((v,SCOUT_HOME,t+1) for v in sorted(near(a)) if
                all(triple((a,B,c),(v,B,SCOUT_HOME),M) for M in scenes))
    p=bfs((A,SCOUT,0),lambda v:dock(v[0],scenes),nexts)
    return None if p is None else tuple(q[0] for q in p)

@lru_cache(None)
def direct(cell,h=3):
    # Independent brute-force oracle over time-expanded A sequences. Unlike
    # initial(), search per-history feasible word sets before intersecting.
    cand={(A,)}
    for _ in range(h):
        cand={w+(p,) for w in cand for p in near(w[-1])}
    def words(i):
        ms=MODES[i];out=set()
        for w in cand:
            c=(SCOUT,)+(SCOUT_HOME,)*h
            if (dock(w[-1],(ms,)) and all(triple((a,B,x),(b,B,y),ms)
                       for a,b,x,y in zip(w,w[1:],c,c[1:]))):out.add(w[1:])
        return out
    hit=set.intersection(*(words(i) for i in cell))
    return min(hit) if hit else None

@lru_cache(None)
def suffix(cell,a):
    # Common safe route while only the cue cell is available. At CUT2 the
    # local optical read can refine the model. Source owns all deletions.
    union=frozenset().union(*(MODES[i] for i in cell))
    # Restrict scout's lane, since it stays parked thereafter.
    p=bfs((a,B),lambda t:t==(A_HOME,CUT2),
          lambda z:tuple((x,y) for x,y in pairs(*z,union)
                         if SCOUT_HOME not in (x,y) and (z[0]!=A_HOME or x==A_HOME)
                         and z[1]!=CUT2))
    assert p is not None,(cell,a)
    return tuple(p)

class Plant3:
    def __init__(self):
        self.pos=(START_A,START_B,SCOUT_HOME)
        self.scene=frozenset(); self.t=0; self.log=[]
    def go(self,p):
        assert triple(self.pos,p,self.scene),(self.pos,p,self.scene)
        self.pos=p; self.t+=1; self.log.append(('motion',self.t,p))
    def install(self,e):
        assert mask(e)=={e}
        assert not any(block(p,p,(panel(e),),R) for p in self.pos)
        self.scene|={e}; self.log.append(('panel',self.t,e))
    def read_scout(self,scope):
        targets=PANELS[1:2] if scope=='narrow' else TARGETS[1:]
        result=tuple(panel_hit(self.pos[2],e,self.scene) for e in targets)
        self.log.append(('beams',self.t,result))
        assert all(type(i) is bool for i in result)
        if scope=='turn':result=(any(result),)
        return bytes((0x30+sum((1<<k)*v for k,v in enumerate(result)),))

def trial(i,second,source_scope,cert_scope,full,oracle):
    p=Plant3()
    p.go((A,B,SCOUT))
    for e in sorted(MODES[i]): p.install(e)
    assert p.scene==MODES[i]
    original=inspect(p.pos[0])
    callback=None
    with Pipe([str(HERE/'native'),'6']) as radio:
        def radio_send(t,u,v,payload,off=False):
            a,b,c,d,e=radio.ask(f'{t} {u} {v} {payload.hex()} {int(off)}').split()
            row=(int(a),int(b),None if c=='-' else bytes.fromhex(c),int(d),int(e))
            p.log.append(('radio',t,u,v,payload,off,*row))
            return row
        if full:assert radio_send('1.0625','Private','A',b'PREFIX')[2]==b'PREFIX'
        code=p.read_scout(source_scope)
        row=radio_send('1.125','C','A',code,not radio_path(p.pos[2],p.pos[0],p.scene))
        assert row[:3]==((1,0,None) if full else (1,1,code))
        received=row[2]
        assert radio_send('1.25','Side','Far',b'G')[2]==b'G'
        allowed=NOMINAL if cert_scope=='nominal' else WIDER
        cell=tuple(j for j in allowed if received is None or encode(raw(SCOUT,j),source_scope)==received)
        assert i in cell
        path=(direct if oracle else initial)(cell)
        common=frozenset().union(*(MODES[j] for j in cell))
        earliest=distances(CUT2,common).get(B,float('inf'))
        if path is None or 4+earliest+1>15:
            # Real independent safe staging: no invented cue or custody.
            # B stays put rather than attempt an unsupported crossing.
            p.go((START_A,B,SCOUT_HOME))
            p.go((A_HOME,B,SCOUT_HOME))
            return 'withheld',p.log
        for x in path:p.go((x,B,SCOUT_HOME))
        assert p.t==4 and dock(p.pos[0],(p.scene,))
        assert radio_path(p.pos[0],B,p.scene)
        custody=radio_send('4.125','A','B',original)[2]
        assert custody==original
        ack=radio_send('4.25','B','A',b'K')[2]
        assert ack==b'K'
        for x,y in suffix(cell,p.pos[0]):p.go((x,y,SCOUT_HOME))
        assert p.pos==(A_HOME,CUT2,SCOUT_HOME)
        if second:p.install(SECOND)
        fresh=panel_hit(p.pos[1],SECOND,p.scene)
        assert type(fresh) is bool and fresh==second
        p.log.append(('local second read',p.t,fresh))
        union=frozenset().union(*(MODES[j] for j in cell))|({SECOND} if fresh else set())
        egress=bfs(CUT2,lambda q:q==SURFACE,
                   lambda q:tuple(y for y in base[q] if y!=SCOUT_HOME and edge(q,y) not in union))
        assert egress is not None
        for y in egress:p.go((A_HOME,y,SCOUT_HOME))
        # Same scoped always-qualified surface sink as the original fixture.
        callback=radio_send(f'{p.t}.125','B','Surface2',custody)[2]
        assert callback==original and p.t<=15
        return 'finished',p.log

def calibration():
    # Exhaust exact installed physical carriers, not selected routes.
    modes=[attainable(i,R2,2) for i in NOMINAL]
    assert set(modes[0]).isdisjoint(modes[1])
    choices=[p for p in nodes if p not in (A,B) and
             all(radio_path(p,A,MODES[i]) for i in NOMINAL) and raw(p,0, PANELS)!=raw(p,1,PANELS)]
    assert choices==[(2,6),(3,6)]
    assert no_cue(Q(16))[0]==7
    assert [encode(raw(SCOUT,i),'narrow') for i in WIDER]==[b'0',b'1',b'0',b'0']
    assert [encode(raw(SCOUT,i),'wide') for i in WIDER]==[b'0',b'1',b'2',b'0']
    assert initial((0,2,3)) is None and direct((0,2,3)) is None
    assert initial((0,1)) is None and initial((0,2)) is None
    assert [encode(raw(SCOUT,i),'turn') for i in WIDER]==[b'0',b'1',b'1',b'0']
    assert initial((1,2))==direct((1,2))==((0,7),(1,7),(2,7))
    assert distances(CUT2,MODES[1]|MODES[2])[B]==32
    assert initial((0,3))==direct((0,3))==((1,6),(2,6),(3,6))
    assert initial((2,))==direct((2,))==((0,7),(1,7),(2,7))
    for n in range(1,5):
        for c in combinations(WIDER,n):
            assert initial(c)==direct(c)
    print('relay sites',modes,'scout sites',choices,'blind fixed-B custody drives',7)
    print('widened source aliases one first turn; turn-only encoding then aliases two egresses')
    print('exact minimum cue symbols: custody 2, custody plus qualified egress by cut 15: 3')

def main():
    calibration();rows=0
    for second in False,True:
        variants=[(i,'narrow','nominal',False,True) for i in NOMINAL]
        variants += [(i,'narrow','wide',False,i==1) for i in WIDER]
        variants += [(i,'wide','wide',False,True) for i in WIDER]
        variants += [(i,'turn','wide',False,i in (0,3)) for i in WIDER]
        variants += [(i,'wide','wide',True,False) for i in WIDER]
        statuses=[]
        for i,sc,ef,full,expect in variants:
            one,log=trial(i,second,sc,ef,full,False)
            assert (one=='finished')==expect
            assert (one,log)==trial(i,second,sc,ef,full,True)
            statuses.append([i,sc,ef,full,one,max(x[1] for x in log if x[0]=='motion')])
            rows+=2
        for s in statuses: print(int(second),*s)
    print('native episodes incl matched direct',rows)
if __name__=='__main__':main()
