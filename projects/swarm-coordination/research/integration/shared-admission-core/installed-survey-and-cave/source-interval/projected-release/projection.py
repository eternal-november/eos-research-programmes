from contextlib import contextmanager
from fractions import Fraction as Q
from pathlib import Path
from subprocess import Popen,PIPE
import json,sys
HOME=Path(__file__).resolve().parent
@contextmanager
def source(p,catalog):
 p.mkdir()
 with Popen([sys.executable,'-I',str(HOME/'phase_port.py')],cwd=p,stdin=PIPE,stdout=PIPE,text=True) as child:
  print(json.dumps(catalog),file=child.stdin,flush=True)
  def ask(op,t,*args):
   print(json.dumps([op,str(t),*args]),file=child.stdin,flush=True)
   return json.loads(child.stdout.readline())
  try:yield ask
  finally:
   child.stdin.close();assert child.wait(timeout=4)==0;child.stdout.close()
def path_edges(w,pos,target,scene):
 banned={e for e in w.E if w.block(*e,scene,w.R)}
 d=w.distances(target,banned)
 path=[pos]
 while path[-1]!=target:
  path.append(min(v for v in w.base[path[-1]] if w.edge(v,path[-1]) not in banned and d.get(v,99)==d[path[-1]]-1))
 return tuple(w.edge(u,v) for u,v in zip(path,path[1:]))
