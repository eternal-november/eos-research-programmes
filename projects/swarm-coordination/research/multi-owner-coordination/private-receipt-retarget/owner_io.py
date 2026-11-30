"""Isolated authority-process interface and same-observation direct control."""
from pathlib import Path
import json,subprocess,sys

ROOT=Path(__file__).resolve().parent
AUTH=[sys.executable,"-B",str(ROOT/"consent.py")]

class Local:
    def __init__(self,path,direct):
        self.direct=direct;self.seen=False;self.ack=False;self.path=path
        self.p=None if direct else subprocess.Popen([*AUTH,"act-source",str(path)],text=True,
                              stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    def get(self,cmd):
        if self.direct:
            from consent import query
            ready,held,pre=query(self.path)
            if cmd=="status":return str(int(ready != 0)*1 + (2 if self.seen else 0))
            if cmd.startswith("status-"):
                state=cmd[-1];self.seen |= state in "13";self.ack |= state in "23";return "read"
            if cmd=="retry":return "R" if ready and not self.ack else "-"
            if cmd=="emit":return "R" if ready else "-"
            if cmd=="seen-R":self.seen=True;return "read"
            assert cmd=="act"
            return "brake" if ready and (self.seen or pre) else "coast"
        print(json.dumps([cmd]),file=self.p.stdin,flush=True)
        return json.loads(self.p.stdout.readline())
    def close(self):
        if self.p:
            self.p.stdin.close()
            assert self.p.wait(timeout=3)==0
            self.p.stdout.close()

