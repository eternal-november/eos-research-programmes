"""Warehouse publisher restart and a separate held receipt commitment."""
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,json,os,subprocess,sys
from itertools import product
from support import family,conclude,direct

root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/"inputs"))
from controller import selector
from invoke import normalize
from search import advance,direct as direct_plan
from native import initial,first_rebind,transitions,view
from dataclasses import replace

def worker(db,op,*args,crash=False):
    r=subprocess.run([sys.executable,"-B",str(root/"inputs"/"worker_keyed.py"),str(db),op,*map(str,args)],
                     capture_output=True,text=True)
    assert r.returncode==(82 if crash else 0),r.stderr
    return None if crash else json.loads(r.stdout)

def oneworld(tmp,side,stage,crashes,network,regime,may_drop,blind):
    db=tmp/"db"
    tmp.mkdir()
    old=stage=="old"
    assert worker(db,"init")=="ready"
    available=0
    charged=0
    world=tread=None
    choose=selector("timely","normal",5)
    with subprocess.Popen([sys.argv[1],"2"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as wire:
        def send(t,key,good):
            wire.stdin.write(f"{t} {int(good)} {key}\n")
            wire.stdin.flush()
            x,a,b=wire.stdout.readline().split()
            return x,int(a),int(b)
        assert send(0,"D",True)==("D",1,1)
        assert worker(db,"first")=="applied"
        worker(db,"crash-entry",stage,crash=True)
        with closing(sqlite3.connect(db)) as c,c:
            c.execute("create table probe_permit(name text,from_cut int,until_cut int)")
            c.execute("insert into probe_permit values ('old-O',2,3)")
        assert worker(db,"fault",side)=="applied"
        mid,_,_=worker(db,"truth")
        common=(mid["phase"],mid["grant"],mid["image"])
        for t in range(2,6):
            if t<=3 and not available:
                r=subprocess.run([sys.executable,"-B",str(root/"result"/"observe.py"),str(db),str(t),str(int(crashes>0))],
                                 capture_output=True,text=True)
                if crashes:
                    crashes-=1
                    assert r.returncode==85 and r.stdout==""
                else:
                    available=1
                    assert r.returncode==0,r.stderr
                    reading=json.loads(r.stdout)
                    if reading["notice"]:
                        cb,a,b=send(t,"E",not network)
                        assert (cb,a,b)==(("-",2,1) if network else ("E",2,2))
                        tread=cb=="E"
                        charged=a
            obs=list(worker(db,"view","timely"))
            assert obs[3]==side
            # A local occupancy observation remains available, but the
            # handler no longer gets the old result bit in the control view.
            obs[5]&=~2
            if t==2:
                # Inherited selector has not been given a promised old result.
                action={"north":"right","south":"left"}[obs[3]]
            elif t==3:
                action="exit"
            else:
                if t==4:
                    rec=bool(tread)
                    world=conclude(list(family(regime,may_drop)),rec)
                    assert world==direct(regime,may_drop,rec)
                    if blind and world is None:world=True
                    if world is False:
                        raw=frozenset(z for v in transitions(first_rebind(initial()),"enter","normal")
                                      for z in (v,replace(v,work=v.work|2)))
                        for aa in ({"north":"right","south":"left"}[obs[3]],"exit"):
                            raw=frozenset(z for group in advance(raw,aa,"normal","timely") for z in group)
                        b=frozenset(z for z in raw if view(z,"timely")==normalize(obs))
                        assert b
                if world is False:
                    action=choose(b)
                    match=next((r[0] for h in range(1,6) if (r:=direct_plan(b,"normal","timely",h))),None)
                    assert action==match
                else:
                    action="wait"
            assert worker(db,"issue",t,action,2)=="applied"
            if t>=4 and world is False:
                obs=list(worker(db,"view","timely"))
                tl=[b1 for b1 in advance(b,action,"normal","timely") if view(next(iter(b1)),"timely")==normalize(obs)]
                assert len(tl)==1
                b=tl[0]
        wire.stdin.close()
        assert wire.wait()==0
    final,effects,rows=worker(db,"truth")
    for idx,rec in enumerate(effects):
        before,after=map(json.loads,rec[2:])
        if idx:assert json.loads(effects[idx-1][3])==before
        xy={tuple(p[:2]) for p in after["image"][1]}
        assert len(xy)==len(after["image"][1])
    assert json.loads(effects[-1][3])==final
    duties={s:(t,json.loads(q)) for s,t,q in rows}
    assert duties["D"][0]==2 and duties["S"][0]==3
    if old:
        assert duties["O"]==(1,[0,2,2])
    elif world is False:
        assert duties["O"]==(5,[1 if side=="north" else 2,2,2])
    else:
        assert "O" not in duties
    return bool(tread),world,"O" in duties,charged,common

def main():
    with TemporaryDirectory() as d:
        p=Path(d)
        plus={}
        for side,old,crash in product(("north","south"),("old","setup"),(0,1)):
            got=oneworld(p/f"ok-{side}-{old}-{crash}",side,old,crash,False,"one-retry",False,False)
            assert got[:3]==(old=="setup",old=="old",True)
            plus[side,old,crash]=got[4]
        assert all(plus[s,"old",c]==plus[s,"setup",c] for s,c in product(("north","south"),(0,1)))
        for side in ("north","south"):
            # Same blank: operation absent from local history but source crashed twice;
            # or operation absent, emitted exception physically charged then omitted.
            for i,fail in enumerate(((2,False,"unbounded",False),(0,True,"one-retry",True))):
                g=oneworld(p/f"hold-{side}-{i}",side,"setup",*fail,False)
                assert g[:3]==(False,None,False)
                naive=oneworld(p/f"blind-{side}-{i}",side,"setup",*fail,True)
                assert naive[:3]==(False,True,False)
                assert g[3]==naive[3]==(2 if fail[1] else 0)
        for i,side in enumerate(("north","south")):
            landed=oneworld(p/f"widen-delivered-{i}",side,"setup",1,False,"one-retry",True,False)
            silent=oneworld(p/f"widen-old-{i}",side,"old",1,False,"one-retry",True,False)
            assert landed[:3]==(True,False,True) and silent[:3]==(False,None,True)
    print("eight authorized warehouse commitments; bounded publisher retry and receipt status transfer")
    print("two silent failure modes: read never completed vs exception charged and lost; D and S preserved")
    print("under possible channel loss, successful E remains usable but even true no-send is not a certificate")
if __name__=="__main__":main()
