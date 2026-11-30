"""A separate digital effect owner, after an already durable admission."""
import json,os,sqlite3,sys

def db(path):
    d=sqlite3.connect(path,isolation_level=None)
    d.execute("pragma synchronous=full")
    return d
def execute(path,op,who,x,y,z):
    d=db(path)
    if op=="arrived":
        assert who=="receiver/Far" and 2<=x<=y and x<=z
        d.executescript("""create table intake(occ text primary key, data text, at int, until int, due int);
          create table tick(now int);
          create table effects(occ text primary key, data text, cut int);""")
        d.execute("begin immediate")
        d.execute("insert into intake values('new/work','work',?,?,?)",(x,y,z))
        d.execute("insert into tick values(?)",(x,))
        d.commit()
        return "retained"
    d.execute("begin immediate")
    cut,=d.execute("select now from tick").fetchone()
    if op=="clock":
        assert who=="local/application-clock" and x>cut
        d.execute("update tick set now=?",(x,))
        d.commit()
        return "advanced"
    assert op in ("before","after","normal") and who=="authorized/S-handler"
    old=d.execute("select data,cut from effects where occ='new/work'").fetchone()
    if old is not None:
        d.rollback()
        return ["read",*old]
    payload,start,until,due=d.execute("select data,at,until,due from intake where occ='new/work'").fetchone()
    if not start<=cut<=min(until,due):
        d.rollback()
        return "owed"
    d.execute("insert into effects values('new/work',?,?)",(payload,cut))
    if op=="before":os._exit(73)
    d.commit()
    if op=="after":os._exit(74)
    return ["written",payload,cut]
if __name__=="__main__":
    path,op,who,*nums=sys.argv[1:]
    print(json.dumps(execute(path,op,who,*map(int,nums))))
