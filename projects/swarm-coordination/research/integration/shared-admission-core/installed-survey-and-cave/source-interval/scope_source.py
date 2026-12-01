from contextlib import contextmanager
from subprocess import Popen,PIPE
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent

@contextmanager
def plant(root,initial,limit):
    root.mkdir()
    with Popen([sys.executable,'-I',str(HERE/'scope_writer.py'),str(initial),str(limit)],
               cwd=root,stdin=PIPE,stdout=PIPE,text=True) as p:
        def call(op,t=None,*args):
            row=[op] if t is None else [op,str(t),*map(str,args)]
            if op=='replace':row[-1]=int(row[-1])
            print(json.dumps(row),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        try:yield call
        finally:
            p.stdin.close();assert p.wait(timeout=4)==0;p.stdout.close()
