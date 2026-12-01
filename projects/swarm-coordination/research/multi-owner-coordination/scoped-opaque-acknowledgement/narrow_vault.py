"""Trusted local shared receipt provider. Exit or release ACK only."""
from contextlib import closing
from fractions import Fraction
from pathlib import Path
import argparse,json,os,sqlite3,sys

sys.path.insert(0,str(Path(__file__).resolve().parent/'held'))
from native_index import ScopedIndex

def initialize(c):
    c.executescript('''
    create table if not exists received(job int, custody int, payload text,
        primary key(job,custody));
    create table if not exists permits(ticket text primary key, job int, custody int,
        holder_incarnation int, until_cut text);
    ''')

def query(mode,c,job,custody,current,grant,use):
    if not grant:return None
    ident=c.execute('select job,custody,holder_incarnation,until_cut from permits where ticket=?',
                    (grant,)).fetchone()
    if (not ident or ident[:3]!=(job,custody,current) or
        Fraction(ident[3])<=Fraction(use)):return None
    row=c.execute('select payload from received where job=? and custody=?',
                  (job,custody)).fetchone()
    if not row:return None
    word,=row
    if mode=='native-rifl':
        # The index runs INSIDE the trusted source. Never publish its raw
        # answer as a transcript of the replacement recipient.
        k=(custody+1,job+1)
        f=ScopedIndex(k)
        raw=word.encode()+b'::' if len(word)==4 else bytes.fromhex(word)
        assert len(raw)==6
        f.enter('replay-receipt',raw)
        assert f.consume('replay-receipt',raw)==raw
    return 'K'+f'{job:03x}'

def main():
    p=argparse.ArgumentParser()
    p.add_argument('operation',choices=('observe','receipt-only'))
    p.add_argument('kind',choices=('direct','native-rifl'))
    p.add_argument('db')
    a=p.parse_args()
    row=json.loads(sys.stdin.readline())
    with closing(sqlite3.connect(a.db)) as db:
        initialize(db)
        if a.operation=='observe':
            job,custody,word,cut=row
            assert len(word) in (4,12) and cut in ('before','after')
            db.execute('insert into received values (?,?,?)',(job,custody,word))
            if cut=='after':db.commit()
            os._exit(81)
        result=query(a.kind,db,*row)
        print(json.dumps(result),flush=True)

if __name__=='__main__':main()
