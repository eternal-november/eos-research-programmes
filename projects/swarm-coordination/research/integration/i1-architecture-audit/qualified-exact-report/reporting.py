"""Common typed, durable exact-report adapter. Authority is fixture-scoped.

Native suppliers install their own trigger and qualified decoding law.
No sender or receiver reports terminal status as a historical result.
"""
from contextlib import closing
from dataclasses import dataclass
import json
import sqlite3

@dataclass(frozen=True)
class Query:
    instance: str
    obligation: str
    kind: str = 'exact-history'

    @property
    def key(self):
        return json.dumps([self.instance,self.obligation,self.kind],separators=(',',':'))

@dataclass(frozen=True)
class Exact:
    query: Query
    value: tuple

def init(db, reader, peer, query):
    db.executescript("""
      CREATE TABLE export_scope (reader TEXT NOT NULL, key TEXT NOT NULL, PRIMARY KEY(reader,key));
      CREATE TABLE confirm_scope (peer TEXT NOT NULL, key TEXT NOT NULL, PRIMARY KEY(peer,key));
      CREATE TABLE report (key TEXT PRIMARY KEY, evidence TEXT NOT NULL, confirmed INTEGER DEFAULT 0);
    """)
    if reader is not None:
        db.execute('INSERT INTO export_scope VALUES (?,?)',(reader,query.key))
    if peer is not None:
        db.execute('INSERT INTO confirm_scope VALUES (?,?)',(peer,query.key))
    db.commit()

def export(db, reader, query, decode):
    if query.kind!='exact-history':
        return None
    sql="""SELECT report.evidence FROM report JOIN export_scope USING (key)
           WHERE key=? AND export_scope.reader=?"""
    row=db.execute(sql,(query.key,reader)).fetchone()
    return None if row is None else Exact(query,tuple(decode(row[0])))

def consume(path, message):
    assert isinstance(message,Exact) and message.query.kind=='exact-history'
    with closing(sqlite3.connect(path,isolation_level=None)) as db:
        db.execute('CREATE TABLE IF NOT EXISTS inbox(key TEXT PRIMARY KEY, result TEXT NOT NULL)')
        db.execute('BEGIN IMMEDIATE')
        key,body=message.query.key,json.dumps(message.value)
        old=db.execute('SELECT result FROM inbox WHERE key=?',(key,)).fetchone()
        if old is None:
            db.execute('INSERT INTO inbox VALUES (?,?)',(key,body))
        else:
            assert old==(body,)
        db.commit()
    return message

def confirm(db, peer, queried, reply, decode):
    # Validate a prior lawful delivery with an independent receiver
    # obligation. Current permission to read/forward need not survive.
    db.execute('BEGIN IMMEDIATE')
    row=db.execute('SELECT evidence FROM report JOIN confirm_scope USING(key) WHERE key=? AND peer=?',
                   (queried.key,peer)).fetchone()
    expected=None if row is None else Exact(queried,tuple(decode(row[0])))
    valid=queried.kind=='exact-history' and expected is not None and expected==reply
    if valid:
        assert db.execute('UPDATE report SET confirmed=1 WHERE key=?',(queried.key,)).rowcount==1
    db.commit()
    return valid

def report_status(db, q):
    row=db.execute('SELECT confirmed FROM report WHERE key=?',(q.key,)).fetchone()
    return "unavailable" if row is None else "owed" if row==(0,) else "confirmed"
