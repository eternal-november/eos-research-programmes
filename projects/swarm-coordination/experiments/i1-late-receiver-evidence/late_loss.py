"""One old paid diagnostic, a later masked offer, and scope loss before delivery."""
from family import receipt, Wire, NH, NQ, install_receiver, qualified
from effect import run
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import product
from collections import Counter
import sqlite3, json, sys

def encode(mode, h, q, prepared):
    if mode == 'tight15':
        assert q < 15
        return h*15+q
    if mode == 'protect-old':
        # Fully identify Q for H=0..14 and Q<14 for H=15; always identify H.
        return h*16+q if h < 15 else 240+min(q,14) if h == 15 else 255
    return (h//2)*NQ+q if prepared else h

def decode(mode, byte, prepared, observation):
    if mode == 'tight15': return divmod(byte,15)
    if mode == 'protect-old':
        if byte < 240: return divmod(byte,16)
        if byte < 254: return 15,byte-240
        return (15 if byte==254 else 16),None
    if not prepared: return byte,None
    if observation is None:
        high,q=divmod(byte,NQ)
        # The Q field has independent provenance; the H field alone is ambiguous
        # except in the top block, where the declared H range has one member.
        if high==8: return 16,q
        return None,q
    return 2*(byte//NQ)+observation,byte%NQ

def trial(exe,path,requested_h,requested_q,active,failure,mode):
    h0=receipt(path/'prior.sqlite',requested_h^1)['old'][2]
    h=receipt(path/'h.sqlite',requested_h)['old'][2]
    q=receipt(path/'q.sqlite',requested_q)['old'][2]
    assert (h0,h,q)==(requested_h^1,requested_h,requested_q)
    banks=[path/'B1',path/'B2']
    backup=path/'old-bank'
    for p in banks: install_receiver(p,h0,1,True,False)
    mirror=path/'separate-journal-B2'
    if mode=='split-journal': install_receiver(mirror,h0,1,True,False)
    lease=path/'scope-B2'
    with sqlite3.connect(lease) as db:
        db.execute('CREATE TABLE read_grant(source TEXT PRIMARY KEY, gen INTEGER)')
        db.execute('INSERT INTO read_grant VALUES(?,?)',('H',2))
    with sqlite3.connect(banks[1]) as db,sqlite3.connect(backup) as bak:db.backup(bak)
    w=Wire(exe)
    assert w.send(0,True,'S0','D0',ord('d'))==('S0',ord('d'),1)
    for j,p in enumerate(banks,1):
        status=int(j==2)
        source,byte,used=w.send(0,True,f'S{j}',f'B{j}',(status<<1)|(h%2))
        assert source==f'S{j}' and used==1 and byte//2==status
        with sqlite3.connect(p) as db: db.execute('INSERT INTO local_observation VALUES(?,?,?)',('H',2,byte%2))
        if j==2 and mode=='split-journal':
            with sqlite3.connect(mirror) as db: db.execute('INSERT INTO local_observation VALUES(?,?,?)',('H',2,byte%2))
    assert w.send(2,True,'S0','B3',ord('r'))==('S0',ord('r'),2)
    proof=sum(1<<i for i,b in enumerate(banks) if qualified(b,'H',2) is not None)
    sender,tag,n=w.send(3,True,'P','Q',proof)
    assert (sender,tag,n)==('P',3,1)
    # Commit to both bodies using only the last admissible sending observation.
    bodies=tuple(encode(mode,h,q,bool(tag&(1<<i))) for i in range(len(banks)))
    if failure in ('restore','common-restore'):
        with sqlite3.connect(backup) as old,sqlite3.connect(banks[1]) as db:old.backup(db)
        if failure=='common-restore':
            with sqlite3.connect(backup) as old,sqlite3.connect(mirror) as db:old.backup(db)
    elif failure=='retire':
        with sqlite3.connect(lease) as db:db.execute("DELETE FROM read_grant WHERE source='H' AND gen=2")
        # Original bit may still occupy storage, but is no longer usable.
        with sqlite3.connect(banks[1]) as db:db.execute("UPDATE local_observation SET gen=3 WHERE gen=2")
    got=[]
    for i,p in enumerate(banks):
        j=i+1
        src,byte,n=w.send(4,j==active,f'S{j}',f'B{j}',bodies[i])
        assert n==2
        if src=='-':continue
        assert (src,byte)==(f'S{j}',bodies[i])
        bit=qualified(p,'H',2)
        # Unlike custody, this independently readable authority need not roll
        # back with either journal. Receiver only sees its current local rows.
        if j==2:
            with sqlite3.connect(lease) as db:
                cur=db.execute("SELECT 1 FROM read_grant WHERE source='H' AND gen=2").fetchone()
            if not cur:bit=None
            elif bit is None and mode=='split-journal':bit=qualified(mirror,'H',2)
        if failure=='restore' and active==2 and mode=='qualified':
            obsolete=qualified(p,'H',1)
            assert obsolete is not None
            assert decode(mode,byte,True,obsolete)!=(h,q)
        got.append(decode(mode,byte,bool(tag&(1<<i)),bit))
    assert len(got)==1
    reply=got[0]
    if mode in ('qualified','split-journal'):
        loss=failure and (mode!='split-journal' or failure!='restore')
        assert reply==((None,q) if loss and active==2 and h<16 else (h,q))
    elif mode=='tight15':
        assert reply==(h,q)
    else:
        assert reply==(h,q if h<15 or (h==15 and q<14) else None)
    assert len(run(path/'h.sqlite','truth',[])[-2])==len(run(path/'q.sqlite','truth',[])[-2])==1
    w.close()
    return 'pair' if None not in reply else 'older-only' if reply[0] is not None else 'newer-only'

def max_sound_joint(symbols):
    # Exact H requires disjoint codebooks. For one H, k<16 symbols need
    # one nonsingleton class, so there are at most k-1 exact Q values.
    dp={0:0}
    for _ in range(NH):
        nxt={}
        for used,exact in dp.items():
            for k in range(1,NQ+1):
                n=used+k
                if n<=symbols:
                    nxt[n]=max(nxt.get(n,-1),exact+(NQ if k==NQ else k-1))
        dp=nxt
    return max(dp.values())

def main(exe):
    assert (max_sound_joint(256),max_sound_joint(257))==(254,256)
    out={'max_sound_pairs_with_older_guaranteed':{'forced_octet':254,'including_silence':256}}
    for mode,nq in (('qualified',16),('protect-old',16),('tight15',15),('split-journal',16)):
        for failure in (None,'restore','retire')+(('common-restore',) if mode=='split-journal' else ()):
            ctr=Counter()
            for h,q,b in product(range(NH),range(nq),(1,2)):
                with TemporaryDirectory() as t:
                    ctr[f'B{b}:'+trial(exe,Path(t),h,q,b,failure,mode)]+=1
            out[mode+':'+str(failure)]=dict(ctr)
    print(json.dumps(out,sort_keys=True))

if __name__=='__main__': main(sys.argv[1])
