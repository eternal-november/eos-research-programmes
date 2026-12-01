"""Optical release uses bound relation, not the realized private pair."""
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import sqlite3

from formation_phase_factor import Owner,RadioClose
from formation_joint_tail import Tail,comp,reference,Radio,stamp,DUTY,direct_bound
from formation_custody_join import observed,p,GUARD,leg,HIDDEN
from tree_tail import Local,Tree,Edge,controls

ROWS=((Q(3,2),Q(9,4)),(Q(13,8),Q(19,8)))
SUPPORT={2:frozenset(((0,1),(1,0))),3:frozenset(((0,0),(1,1)))}
DOWN={0:None,1:0}

def source_records(owners):
    out={}
    for v,o in enumerate(owners):
        generation,held=o.db.execute('select gen,held from binding').fetchone()
        assert held==1
        prior=tuple(o.db.execute('select t,n from owned where phase=? order by t',('first',)))
        assert len(prior)==2
        out[v]=Local(generation,tuple((j,((Q(t,32),n),)) for j,(t,n) in enumerate(prior)))
    return out

def installed_codes(db,records):
    local={v:dict(r.rows) for v,r in records.items()}
    outputs={}
    t=None
    for g, in db.execute('select distinct gen from admitted order by gen'):
        exact=frozenset(db.execute('select a,b from admitted where gen=?',(g,)))
        e=Edge(g,1,1,exact)
        if t:t.put(1,e)
        else:t=Tree(DOWN,records,{1:e})
        exists,cut=t.boundary(1)
        assert exists
        # The comparator certifies from the same edge and local records.
        rows=tuple((local[0][a][0][0],local[1][b][0][0]) for a,b in exact)
        token=Tail(g,1,cut)
        assert comp(token,DUTY)==reference(rows,4)==direct_bound(token,4)
        outputs[g]=token
    assert tuple(outputs)==(2,3)
    assert outputs[2].after==Q(13,8) and outputs[3].after==Q(9,4)
    return outputs

def replay(root,gen,pair,miss):
    with sqlite3.connect(root/'binding.db') as db:
        db.executescript('''
          create table current(gen int primary key, held int);
          create table admitted(gen int,a int,b int,primary key(gen,a,b));
          create trigger keep_scope before update of gen on current when old.held
            begin select raise(abort,'relation held');end;
          create trigger keep_rows before update on admitted when (select held from current)
            begin select raise(abort,'relation held');end;
          create trigger keep_add before insert on admitted when (select held from current)
            begin select raise(abort,'relation held');end;
          create trigger keep_remove before delete on admitted when (select held from current)
            begin select raise(abort,'relation held');end;
        ''')
        db.execute('insert into current values (2,0)')
        db.executemany('insert into admitted values (?,?,?)',
                       ((g,a,b) for g,rows in SUPPORT.items() for a,b in rows))
        owners=[Owner(n,root/f'{n}.db',1,{'first':tuple(((t,1),) for t in row)})
                for n,row in zip(('C','B'),ROWS)]
        try:
            old=tuple(o.certify() for o in owners)
            # Only this link changes; the local certificates and paid
            # schedule menus remain byte-identical.
            db.execute('update current set gen=?',(gen,))
            new=tuple(o.certify() for o in owners)
            assert old==new and all(o.hold(c) for o,c in zip(owners,old))
            current,=db.execute('select gen from current').fetchone()
            db.execute('update current set held=1')
            assert db.execute('select 1 from admitted where gen=? and a=? and b=?',(current,*pair)).fetchone()==(1,)
            slots=[o.actual('first',row[i]) for o,row,i in zip(owners,ROWS,pair)]
            codes=installed_codes(db,source_records(owners))
            with RadioClose(Radio(5)) as radio:
                # Settled version attestation from the held modeled scope,
                # no realized row, private schedule or future ACK.
                tx,rx,got,*_=radio.send('0.25','A','Side',bytes([current]),miss)
                assert tx and bool(rx)==(not miss)
                token=codes[got[0]] if got else None
                release=comp(token,DUTY) if token else None
                assert release==(direct_bound(token,4) if token else None)
                for t,s in sorted(zip(slots,('C','B'))):
                    assert radio.send(stamp(t),s,'Surface2',b'P')[2]==b'P'
                r=release or Q(11,4)
                bridge=('A','B')[min(observed(p(r-GUARD),HIDDEN))]
                assert radio.send(stamp(r-GUARD),'P',bridge,b'2')[2]==b'2'
                assert radio.send(stamp(r),bridge,'Side',b'2')[2]==b'2'
                assert leg(HIDDEN,release)
                if release is not None:
                    assert radio.send(stamp(r+Q(1,4)),'Side','Surface2',b'DUTY')[2]==b'DUTY'
                assert radio.send('8.25','P','A',b'S')[2]==b'S'
                assert radio.send('8.75','A','Surface2',b'S')[2]==b'S'
                return release
        finally:
            for o in owners:o.close()

if __name__=='__main__':
    controls()
    n=0
    for g in SUPPORT:
        for pair,miss in product(SUPPORT[g],(False,True)):
            with TemporaryDirectory() as d:r=replay(Path(d),g,pair,miss)
            assert r==(Q(21,8) if g==2 and not miss else None)
            n+=1
    print(n,'native same-local-menu runs: relation-only rebind with paid current notice or safe hold')
    print('opposite pairing releases at 21/8; same-side relation has no guaranteed release by the old deadline')
