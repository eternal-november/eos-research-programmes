"""Coordinator cannot recover the actuator by replaying its own journal."""
import sqlite3
import subprocess
import json
import os
from pathlib import Path
import sys

def plant(p,op,*args):
    exe=Path(__file__).resolve().with_name('plant.py')
    return json.loads(subprocess.check_output([sys.executable,'-B',str(exe),str(p),op,*map(str,args)],text=True))
def open_db(path):
    d=sqlite3.connect(path,isolation_level=None)
    d.execute('pragma synchronous=full')
    d.executescript('create table if not exists sent(slot primary key,gen,a);'
                    'create table if not exists replies(slot primary key,body);')
    return d
def issue(d,p,slot,gen,a,scenario,arm,crash):
    # The effect boundary belongs to another process and DB.
    d.execute('insert or ignore into sent values(?,?,?)',(slot,gen,a))
    out=plant(p,'apply',slot,gen,a,scenario,arm)
    if crash:os._exit(73)
    if out!=['denied']:
        d.execute('insert into replies values(?,?)',(slot,json.dumps(out)))
    return out
if __name__=='__main__':
    log,p,slot,gen,a,scenario,arm,crash=sys.argv[1:]
    print(json.dumps(issue(open_db(log),p,*map(int,(slot,gen,a,scenario)),arm,crash=='1')))
