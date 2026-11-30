"""Independent owned binding records with an atomic event journal."""
import sqlite3,sys,json

def event(db, op,*args):
    with sqlite3.connect(db) as d:
        d.execute("begin immediate")
        if op=="start":
            owner,endpoint,current=args
            d.executescript("""
                create table topology(owner text, endpoint text, resource text, seq int);
                create table receipts(seq integer primary key,
                    record text not null);
                create table proof(source text, version int, record text,
                    primary key(source,version));
            """)
            d.execute("insert into topology values (?,?,?,0)",(owner,endpoint,current))
            return "ready"
        who,e,old,s=d.execute("select * from topology").fetchone()
        if op=="head":return [who,s]
        if op=="read":
            row=d.execute("select record from receipts where seq=?",(int(args[0]),)).fetchone()
            return json.loads(row[0]) if row else None
        if op=="remember":
            # Called only through the named fixture-bound authority channel.
            # The emitter's bytes, rather than the listener's prediction,
            # are consumed; provenance for an arbitrary caller is not claimed.
            r=json.loads(args[0])
            assert who=="B" and r==["A",1,"O","P","J",[]]
            d.execute("insert into proof values ('A',1,?)",(args[0],))
            return "recorded"
        assert op=="move" and len(args)==1
        new=args[0]
        parents=[] if s==0 else [[who,s]]
        if who=="A":
            assert (e,old,s,new)==("O","P",0,"J")
        else:
            assert who=="B" and e=="S"
            if s==0:assert (old,new)==("Far","")
            else:
                assert (s,old)==(1,"") and new in {"J","Far"}
                if not d.execute("select 1 from proof where source='A' and version=1").fetchone():
                    return "missing qualified parent"
                parents.append(["A",1])
        r=[who,s+1,e,old,new,parents]
        d.execute("update topology set resource=?,seq=?",(new,s+1))
        d.execute("insert into receipts values (?,?)",(s+1,json.dumps(r)))
        return r
if __name__=="__main__":print(json.dumps(event(*sys.argv[1:])))
