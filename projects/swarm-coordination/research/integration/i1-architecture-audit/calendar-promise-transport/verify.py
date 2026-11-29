from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
from compose import compare,OFFSETS
from prior_release import plant, step, pos, T, N
from writers import db, init_consumer, init_supplier, commit_entry, fence, proof, accept, amend, state, TRANSFER

@lru_cache(None)
def physical(entry,offset,busy):
    # This verifier compares the compiled horizon to movement outcomes;
    # only the scorer sees source truth from both parties.
    w,side=plant(),plant()
    a,b=w.agents
    clear=release=None
    for tick in range(12):
        if tick==busy:
            step(side,a=T.LEFT)
            assert side.agents[0].dir==N.Direction.LEFT
        if tick==entry+offset or (tick>entry+offset and tick!=busy and 1<b.x<4):
            step(w,b=T.FORWARD)
            if b.x==4 and clear is None: clear=tick
        if tick==8:
            assert pos(a)==(3,2)
            step(w,a=T.FORWARD)
            release=tick if pos(a)==(3,1) else None
    return clear,release

def input_process(file,presented,crash):
    r=subprocess.run([sys.executable,'-B',str(Path(__file__).with_name('worker.py')),
                      str(file),str(presented),'crash' if crash else 'normal'],capture_output=True,text=True)
    assert r.returncode in (0,73),r.stderr
    return None if r.returncode==73 else tuple(json.loads(r.stdout))

def simulate(tmp,order,crash,drop,exact):
    cp=tmp/'consumer.db'
    c,s=db(cp),db(tmp/'supplier.db')
    init_consumer(c);init_supplier(s)
    acknowledged=False;latest=None
    slot_menu=(7,) if exact else (6,7)
    for ev in order:
        if ev=='take':
            out=input_process(cp,4,crash)
            if out==('stale offer',None):
                out=input_process(cp,3,crash)
            if out is None: assert crash
            else: assert out[0]=='committed'
        elif ev=='fence': fence(c)
        elif ev=='report':
            p=proof(c)
            assert not accept(s,('wrong','crossing-17',False))
            assert not accept(s,TRANSFER+('open',))
            if not drop:
                acknowledged=accept(s,p) and not p[2]
                if p is not None: assert accept(s,p)
        elif ev=='amend':
            latest,rows=amend(s,slot_menu)
            assert latest == (7 if acknowledged else (None if exact else 6))
            if latest!=7: assert rows[7]==(9,4,2)
        else: raise AssertionError(ev)
    entry,fenced=state(c)
    assert fenced and entry in (3,4)
    assert commit_entry(c,4)==('exact prior',entry)
    slot=s.execute('select slot from supplier').fetchone()[0]
    assert slot==(latest or 5)
    for offset in OFFSETS:
        clear,released=physical(entry,offset,slot)
        assert clear is not None and clear<=8 and released==8
    return latest,entry

def main():
    # Old and new endpoints pass. One mixed endpoint fails. Neither source
    # erases a committed crossing when the installed entry scope narrows.
    assert compare((4,),[5])[1][5][0]==8
    assert compare((3,),[7])[1][7][0]==8
    assert compare((4,),[7])[1][7][0]==9
    assert physical(4,2,7)==(9,None)
    for entries,slots in product(((3,),(4,),(3,4)),((5,),(6,),(7,),(5,6,7))):
        chosen,rows=compare(entries,slots)
        valid=[]
        for slot in slots:
            if all((r:=physical(e,o,slot))[0] is not None and r[0]<=8 and r[1]==8
                   for e,o in product(entries,OFFSETS)):
                valid.append(slot)
        assert chosen==max(valid,default=None)
    counts=Counter()
    for order,crash,drop,exact in product(permutations(('take','fence','report','amend')),
                                           (False,True),(False,True),(False,True)):
        with TemporaryDirectory() as tmp:
            slot,entry=simulate(Path(tmp),order,crash,drop,exact)
            counts['unchanged' if slot is None else f'calendar {slot}']+=1
            counts[f'entry {entry}']+=1
            counts['offset replays']+=3
    assert sum(counts[k] for k in ('unchanged','calendar 6','calendar 7'))==192
    print(dict(sorted(counts.items())))
if __name__=='__main__': main()
