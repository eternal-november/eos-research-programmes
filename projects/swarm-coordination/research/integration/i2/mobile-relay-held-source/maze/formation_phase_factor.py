"""Candidate factorization for a qualified common receive phase."""
from dataclasses import dataclass,replace
from fractions import Fraction as Q
from itertools import product
from formation_joint_tail import threshold,comp,Tail,reference,Radio,stamp,DUTY,direct_bound
from formation_custody_join import observed,p,GUARD,leg,HIDDEN
from random import Random
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3

def maximum(*xs):return max((x for x in xs if x is not None),default=None)

def both(x,y):return None if x is None or y is None else min(x,y)

def independent(a,b):
    assert len(a)==len(b)
    return tuple(maximum(a[h],b[h],*(both(a[i-1],b[h-i]) for i in range(1,h+1)))
                 for h in range(len(a)))

@dataclass(frozen=True)
class Scope:
    authority:str
    receiver:str
    clock:str
    generation:int
    phases:tuple

def declared(g,phases):
    return Scope('civil-route-contract','Surface2','native-1/32',g,tuple(sorted(phases)))

@dataclass(frozen=True)
class Local:
    owner:str
    scope:Scope
    # phase stamp and a profile; no full local or joint schedule
    data:tuple

def direct_produce(scope,data,hmax):
    # Direct alternative runs at the SAME local owner, on the same
    # admitted schedules, and emits the exact same fixed interface.
    result=[]
    for z,seq in sorted(data.items()):
        cuts={t for row in seq for t,_ in row}
        tests={c:max(sum(w for t,w in row if t>=c) for row in seq) for c in cuts}
        result.append((z,tuple(maximum(*(c for c,q in tests.items() if q>h))
                               for h in range(hmax+1))))
    return tuple(result)

def export(owner,gen,support,hmax):
    scope=declared(gen,support)
    result=tuple((z,tuple(threshold(xs,h) for h in range(hmax+1)))
                 for z,xs in sorted(support.items()))
    assert direct_produce(scope,support,hmax)==result
    return Local(owner,scope,result)

def compose(a,b):
    A,B=dict(a.data),dict(b.data)
    if (a.owner==b.owner or a.scope!=b.scope or not A or
        tuple(sorted(A))!=a.scope.phases or A.keys()!=B.keys()):return None
    joined=[independent(A[z],B[z]) for z in A]
    return tuple(maximum(*col) for col in zip(*joined))

def product_rows(a,b):
    return tuple(x+y for z in a.keys()&b.keys() for x,y in product(a[z],b[z]))

def test_algebra():
    random=Random(29)
    checks=0
    for _ in range(384):
        def local():
            return {z:tuple(tuple((Q(random.randrange(0,13),4),random.randrange(1,4))
                           for _ in range(random.randrange(4))) for _ in range(3)) for z in range(3)}
        a,b,c=local(),local(),local()
        x,y,z=(export(s,1,src,8) for s,src in zip('ABC',(a,b,c)))
        pr=compose(x,y)
        assert pr==tuple(threshold(product_rows(a,b),h) for h in range(9))
        left=dict(x.data);mid=dict(y.data);right=dict(z.data)
        for phase in left:
            l,m,r=left[phase],mid[phase],right[phase]
            assert independent(independent(l,m),r)==independent(l,independent(m,r))
        checks+=1
    return checks

def coupling_control():
    # Same local admitted schedule sets. A certified co-maximizing
    # joint choice is sufficient, even if not every pair is admitted.
    local=((Q(3,2),),(Q(9,4),))
    antidiag=((0,1),(1,0))
    diag=((0,0),(1,1))
    for pairs in (antidiag,diag):
        for start in (Q(1),Q(15,8),Q(5,2)):
            val=[int(q[0]>=start) for q in local]
            M=max(val)
            actual=max(val[i]+val[j] for i,j in pairs)
            co_witness=any(val[i]==val[j]==M for i,j in pairs)
            assert (actual==2*M)==co_witness
    antiphysical=tuple((local[i][0],local[j][0]+Q(1,8)) for i,j in antidiag)
    assert reference(antiphysical,4)==Q(21,8)
    assert reference(tuple((a[0],b[0]+Q(1,8)) for a,b in product(local,repeat=2)),4) is None
    for a,b in antiphysical:
        actual=Tail(2,1,max(min(x,y) for x,y in antiphysical))
        # Full support compiler is permitted this genuinely coupled
        # scope; Cartesian compiler must not be used as an exact one.
        assert play_native('first',a,b,actual)==Q(21,8)
        cart=Tail(2,1,Q(9,4))
        assert play_native('first',a,b,cart) is None

def times(lo):return tuple(((lo+Q(i,32),1),) for i in (0,1))

def fixture(widen=False):
    a={'first':times(Q(3,2)),'second':times(Q(9,4))}
    b={'first':times(Q(19,8)),'second':times(Q(13,8))}
    if widen:a['late']=a['second'];b['late']=b['first']
    return a,b

def play_native(phase,a,b,compiled):
    # The actual local issue times are supplied only to the native
    # dispatch owners. The optical consumer gets the compiled token.
    assert phase in ('first','second','late')
    choice=comp(compiled,DUTY)
    r=choice or Q(11,4)
    with RadioClose(Radio(5)) as radio:
        for t,s in sorted(((a,'C'),(b,'B'))):
            assert radio.send(stamp(t),s,'Surface2',b'P')[2]==b'P'
        bridge=('A','B')[min(observed(p(r-GUARD),HIDDEN))]
        assert radio.send(stamp(r-GUARD),'P',bridge,b'2')[2]==b'2'
        assert radio.send(stamp(r),bridge,'Side',b'2')[2]==b'2'
        assert leg(HIDDEN,choice)
        if choice is not None:assert radio.send(stamp(r+Q(1,4)),'Side','Surface2',b'DUTY')[2]==b'DUTY'
        assert radio.send('8.25','P','A',b'S')[2]==b'S'
        assert radio.send('8.75','A','Surface2',b'S')[2]==b'S'
        return choice

class RadioClose:
    def __init__(self,radio):self.radio=radio
    def __enter__(self):return self.radio
    def __exit__(self,*args):self.radio.close()

class Owner:
    def __init__(self,name,path,gen,data):
        self.name=name
        self.db=sqlite3.connect(path)
        self.db.executescript("""
           create table binding(gen int,held int, authority text, receiver text, clock text);
           create table owned(phase text, t int, n int);
           create trigger pin before update of gen,authority,receiver,clock on binding when old.held
              begin select raise(abort,'owner scope held'); end;
           create trigger pin_insert before insert on owned when (select held from binding)
              begin select raise(abort,'owner scope held'); end;
           create trigger pin_values before update on owned when (select held from binding)
              begin select raise(abort,'owner scope held');end;
           create trigger pin_delete before delete on owned when (select held from binding)
              begin select raise(abort,'owner scope held');end;
        """)
        with self.db:self.db.execute("insert into binding values(0,0,'civil-route-contract','Surface2','native-1/32')")
        self.install(gen,data)
    def install(self,g,data):
        with self.db:
            self.db.execute('update binding set gen=?',(g,))
            self.db.execute('delete from owned')
            self.db.executemany('insert into owned values(?,?,?)',
                 ((z,int(t*32),w) for z,rr in data.items() for ((t,w),) in rr))
    def certify(self):
        g,=self.db.execute('select gen from binding').fetchone()
        data={}
        for z,t,w in self.db.execute('select phase,t,n from owned'):
            data.setdefault(z,[]).append(((Q(t,32),w),))
        row=self.db.execute('select authority,receiver,clock from binding').fetchone()
        ref=export(self.name,g,data,2)
        return replace(ref,scope=Scope(*row,g,ref.scope.phases))
    def hold(self,record):
        self.db.execute('begin immediate')
        try:
            if self.certify()!=record:return False
            self.db.execute('update binding set held=1')
            return True
        finally:self.db.commit()
    def actual(self,phase,t):
        assert self.db.execute('select held from binding').fetchone()==(1,)
        got=self.db.execute('select t,n from owned where phase=? and t=?',(phase,int(t*32))).fetchone()
        assert got==(int(t*32),1)
        return t
    def close(self):self.db.close()

def main():
    coupling_control()
    print(test_algebra(),'phase-conditioned profile checks and three-owner associativity')
    a,b=fixture(False)
    with TemporaryDirectory() as d:
        C=Owner('C',Path(d)/'c.db',2,a)
        B=Owner('B',Path(d)/'b.db',2,b)
        try:
            oldc,oldb=C.certify(),B.certify()
            aw,bw=fixture(True)
            C.install(3,aw)
            assert compose(C.certify(),oldb) is None
            assert not C.hold(oldc)
            B.install(3,bw)
            x,y=C.certify(),B.certify()
            assert compose(x,y)[1]==Q(73,32)
            assert not B.hold(oldb)
        finally:C.close();B.close()
    for widen in (False,True):
        a,b=fixture(widen)
        with TemporaryDirectory() as d:
            C=Owner('C',Path(d)/'c.db',2+int(widen),a)
            B=Owner('B',Path(d)/'b.db',2+int(widen),b)
            try:
                x,y=C.certify(),B.certify()
                profile=compose(x,y)
                assert profile[1]==(Q(73,32) if widen else Q(53,32))
                assert compose(x,replace(y,scope=replace(y.scope,generation=y.scope.generation-1))) is None
                assert compose(x,replace(y,data=y.data[:-1])) is None
                assert compose(x,replace(y,scope=replace(y.scope,receiver='other'))) is None
                assert compose(x,replace(y,scope=replace(y.scope,clock='other'))) is None
                assert compose(x,replace(y,scope=replace(y.scope,authority='other'))) is None
                assert C.hold(x) and B.hold(y)
                try:C.install(4,fixture(True)[0])
                except sqlite3.IntegrityError:pass
                else:raise AssertionError('mutation crossed current held scope')
                c=Tail(x.scope.generation,1,profile[1])
                assert comp(c,DUTY)==direct_bound(c,4)
                assert comp(c,DUTY)==reference(tuple(tuple(t for t,w in rr) for rr in product_rows(a,b)),4)
                for phase in a:
                    for A,bb in product(a[phase],b[phase]):
                        assert play_native(phase,C.actual(phase,A[0][0]),B.actual(phase,bb[0][0]),c)==(None if widen else Q(21,8))
            finally:C.close();B.close()
    print('20 native phase rows: unchanged marginals and new shared late phase; 4 coupled reference runs expose overcheck')
    print('separate owners reject foreign receiver, clock, authority and mixed generation; held slots remain current')
    print('same-interface local scan and virtual-charge runtime checks tie; common phase product is declared')
if __name__=='__main__':main()
