"""Separate owned writer; an absent reply is not evidence of irreversibility."""
from contextlib import closing
import sqlite3,os,sys,json
SCOPE='prior/inspection/1-1'

def db(path):
    d=sqlite3.connect(path,isolation_level=None)
    d.execute("pragma synchronous=full")
    d.execute("create table if not exists grant_record(occ text primary key, result int)")
    d.execute("create table if not exists exact(occ text primary key, result int)")
    return d

def pay(path,when):
    with closing(db(path)) as d:
        d.execute("begin immediate")
        old=d.execute("select result from exact where occ=?",(SCOPE,)).fetchone()
        if old is not None:return ["read",old[0]]
        permit=d.execute("select result from grant_record where occ=?",(SCOPE,)).fetchone()
        if not permit:return "unqualified"
        d.execute("insert into exact values(?,?)",(SCOPE,permit[0]))
        d.execute("delete from grant_record where occ=?",(SCOPE,))
        if when=="before":os._exit(41)
        d.commit()
        if when=="after":os._exit(42)
        return ["created",permit[0]]

if __name__=="__main__":
    print(json.dumps(pay(sys.argv[1],sys.argv[2])))
