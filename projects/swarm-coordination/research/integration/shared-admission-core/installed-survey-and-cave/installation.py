"""All mission processes use the same pinned transition port and rule book."""
from pathlib import Path
from contextlib import contextmanager
from subprocess import Popen,PIPE
import sys,json,hashlib
HOME=Path(__file__).resolve().parent

def hashes():
    return {x:hashlib.sha256((HOME/x).read_bytes()).hexdigest()
            for x in ('transition_port.py','installed.json')}
@contextmanager
def installed(folder,profile,who):
    Path(folder).mkdir(parents=True,exist_ok=True)
    with Popen([sys.executable,'-I',str(HOME/'transition_port.py'),
                str(HOME/'installed.json'),profile,who],cwd=folder,
               stdin=PIPE,stdout=PIPE,text=True) as p:
        def call(*row):
            print(json.dumps(row),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        try:
            cached=hashes()
            assert call('identity')==[cached['transition_port.py'],cached['installed.json'],profile,who]
            yield call
        finally:
            p.stdin.close();assert p.wait(timeout=4)==0;p.stdout.close()
