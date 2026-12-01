"""Exact qualified absence horizon under signed joint clock/lag support."""
from itertools import product,combinations

def cutoff(D,S):
    return D+max(e+lag for e,lag in S)

def bounds():
    cases=0
    modes=tuple(product(range(-2,3),range(3)))
    for D in range(1,10):
        for size in range(1,4):
            for S in combinations(modes,size):
                all_effects={admit+e+lag for admit in range(D) for e,lag in S}
                h=cutoff(D,S)
                assert max(all_effects)==h-1
                # A certified historical absence sampled at/after h excludes
                # all effects. A read one earlier still aliases the last
                # effect if a receipt is finalized strictly before the sample.
                assert all(v<h for v in all_effects) and h-1 in all_effects
                cases+=1
    P=((0,2),(2,0));R=((0,0),(0,2),(2,0),(2,2))
    assert all({m[i] for m in P}=={m[i] for m in R} for i in (0,1))
    assert cutoff(4,P)==6 and cutoff(4,R)==8
    print(cases,"exact joint support clock/lag bounds; same marginals require cuts 6 vs 8")
if __name__=="__main__":bounds()

def small_race():
    import sqlite3
    from tempfile import TemporaryDirectory
    from pathlib import Path
    with TemporaryDirectory() as d:
        for old_wins,mode in product((False,True),("sample","future-fence","serialize")):
            p=Path(d)/f"{old_wins}-{mode}.db"
            with sqlite3.connect(p) as c:
                c.executescript("""
                create table gate(open integer, viable integer);
                insert into gate values(1,0);
                create table old_receipt(report text primary key);
                create table replacement(report text primary key);
                create trigger no_new_queue before update of viable on gate when new.viable=1 and old.open=0
                 begin select raise(abort,'no new admissions');end;""")
                c.execute("update gate set viable=1")
            def settle(c):
                if c.execute("select viable from gate").fetchone()==(1,):
                    c.execute("insert into old_receipt values('q')")
                    c.execute("update gate set viable=0")
            if old_wins:
                with sqlite3.connect(p) as c:settle(c)
            with sqlite3.connect(p) as c:
                c.execute("begin immediate")
                i=c.execute("select * from old_receipt").fetchone()
                if mode!="sample":c.execute("update gate set open=0")
                if mode=="serialize" and not i:c.execute("update gate set viable=0")
            if i is None:
                with sqlite3.connect(p) as c:c.execute("insert into replacement values('q')")
            with sqlite3.connect(p) as c:
                if not old_wins:settle(c)
                known=sum(c.execute(f"select count(*) from {q}").fetchone()[0]
                    for q in ("old_receipt","replacement"))
                assert known==(2 if not old_wins and mode!="serialize" else 1)
    print("6 actual SQLite orderings: honest absence/future fence can double settle; serialized close-or-return cannot")
if __name__=="__main__":small_race()
