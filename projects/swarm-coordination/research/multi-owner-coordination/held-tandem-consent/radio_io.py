from pathlib import Path
import subprocess
ROOT=Path(__file__).resolve().parent
class Radio:
    def __init__(self,cap=6):
        self.p=subprocess.Popen([str(ROOT/'native'),str(cap)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        self.tape=[]
    def send(self,t,u,v,b,off=False):
        row=f'{t} {u} {v} {b.hex()} {int(off)}'
        print(row,file=self.p.stdin,flush=True)
        a,r,got,T,R=self.p.stdout.readline().split()
        z=(int(a),int(r),None if got=='-' else bytes.fromhex(got),int(T),int(R))
        self.tape.append((row,z));return z
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=3)==0;self.p.stdout.close()

