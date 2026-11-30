"""Two independently durable law updates, with a live inspection."""
import sqlite3,subprocess,sys
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from delta import Index,full,bad,base,A,B,cut
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'source'))
from radio_io import Radio
BASE_REACHED=frozenset(Index(5,base).full())

TRIGGER="create trigger exclusive_insert before insert on amendments when new.val+coalesce((select sum(val) from amendments),0)>1 begin select raise(abort,'only one source change is admitted'); end"
SCHEMA='create table amendments (owner text primary key, val integer, epoch integer)'

def commit(db,owner,val):
    with sqlite3.connect(db) as q:
        q.execute('begin immediate')
        q.execute('insert into amendments values (?,?,1)',(owner,val))

class Plant:
    def __init__(self,k,f):
        self.p=subprocess.Popen([ROOT/'plant'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        print(k,f,file=self.p.stdin,flush=True)
    def op(self,*a):
        print(*a,file=self.p.stdin,flush=True);return self.p.stdout.readline().strip()
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=2)==0;self.p.stdout.close()

def live(a,b,seen_a,seen_b,reserved,actual,k,exclusive):
    P=Plant(k,0);r=Radio(4)
    try:
        with TemporaryDirectory() as td:
            db=Path(td)/'s'
            with sqlite3.connect(db) as q:
                q.execute(SCHEMA)
                if exclusive:q.execute(TRIGGER)
            for owner,val in [('A',a),('B',b)]:
                subprocess.run([sys.executable,'-B',__file__,'--write',str(db),owner,str(val)],check=True)
            with sqlite3.connect(db) as c:
                vals=dict(c.execute('select owner,val from amendments where epoch=1'))
        # One branch in the revised lawful physical envelope. The pending
        # inspection side independently depends on both source amendments.
        xy=tuple(map(int,P.op('capture').split()))
        assert P.op('edit',1,actual)=='applied' and P.op('edit',2,0)=='applied'
        assert P.op('held',reserved)==f'held {reserved}'
        old=r.send('.125','Side','B',bytes([xy[0]*4+xy[1]]))
        za=r.send('.250','A','B',bytes([vals['A']]),not seen_a)
        zb=r.send('.375','P','B',bytes([vals['B']]),not seen_b)
        assert old[2] and (za[2] is not None)==seen_a and (zb[2] is not None)==seen_b
        opts=lambda z: (0,1) if z[2] is None else (z[2][0],)
        # Complete source law: the immutable current envelope is admitted;
        # no further edits after this qualified cut. Explicitly evaluate all
        # permitted masks, not only whichever snapshot the source could read.
        # Never take a union across fully exclusive masks.
        opts_a,opts_b=opts(za),opts(zb)
        masks=[(x,y) for x,y in product(opts_a,opts_b) if not (exclusive and x and y)]
        assert (a,b) in masks
        def check(x,y):
            D=(A if x else set())|(B if y else set())
            ix=Index(5,base);R=set(BASE_REACHED);ix.update(R,D)
            assert R==full(base|D)
            return bad(R,cut)
        q=any(check(x,y) for x,y in masks);assert q==any(x and y for x,y in masks)
        if not q:result=P.op('inspect',0)
        else:
            read=P.op('probe')
            result='owed' if read=='reserved' else P.op('inspect',int(read))
        assert result==('owed' if q and reserved else 'complete')
        assert P.op('side')=='sampled' and r.send('.5','Side','B',b'G')[:3]==(1,1,b'G')
        return result=='complete',q
    finally:P.close();r.close()
def main():
    cases=good=uncertain=0
    for a,b,ha,hb,hold,k,exclusive in product(range(2),repeat=7):
        if exclusive and a and b:continue
        for f in range(1+(a and b)):
            v,q=live(a,b,ha,hb,hold,f,k,exclusive)
            cases+=1;good+=v;uncertain+=q
    print(cases,'native joined amendment scenarios; completed',good,'and required recertification in',uncertain)
    print('Independent old physical diagnostic and charged report complete in every scenario')
    assert live(1,0,0,0,1,0,0,1)==(True,False)
    assert live(1,0,0,0,1,0,0,0)==(False,True)
    print('The same absent notices permit reuse only when the source enforces mutual exclusion')
    with TemporaryDirectory() as td:
        db=Path(td)/'s'
        with sqlite3.connect(db) as c:c.execute(SCHEMA);c.execute(TRIGGER)
        commit(db,'A',1)
        try:commit(db,'B',1)
        except sqlite3.IntegrityError:pass
        else:assert False,'exclusive source accepted both alternatives'
        with sqlite3.connect(db) as c:assert c.execute('select owner from amendments').fetchall()==[('A',)]
    print('The exclusive source rejects the second enabled amendment before commit')
if __name__=='__main__':
    if '--write' in sys.argv:commit(sys.argv[2],sys.argv[3],int(sys.argv[4]))
    else:main()
