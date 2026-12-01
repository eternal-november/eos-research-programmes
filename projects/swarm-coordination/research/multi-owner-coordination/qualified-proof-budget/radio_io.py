from pathlib import Path
import subprocess
ROOT=Path(__file__).resolve().parent
class Radio:
    def __init__(self,cap,left,right):
        self.p=subprocess.Popen([str(ROOT/'native'),str(cap),str(left),str(right)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        self.tape=[]
    def send(self,t,u,v,b,off=False,target=None):
        target=target or v
        row=f'{t} {u} {v} {b.hex()} {int(off)} {target}'
        print(row,file=self.p.stdin,flush=True)
        a,r,got,T,R=self.p.stdout.readline().split()
        z=(int(a),int(r),None if got=='-' else bytes.fromhex(got),int(T),int(R))
        self.tape.append((row,z));return z
    def rx_local(self,owner):
        print(f"-1 Local Local 00 0 {owner}",file=self.p.stdin,flush=True)
        return int(self.p.stdout.readline())
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=3)==0;self.p.stdout.close()

