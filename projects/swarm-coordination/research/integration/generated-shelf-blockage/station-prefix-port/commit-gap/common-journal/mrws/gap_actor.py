"""Build the existing ordered-station observation contract for the common actor."""
import os,sys,json
from pathlib import Path
catalog=json.loads(sys.argv[1])
assert 0<len(catalog)<=9 and len(set(catalog))==len(catalog)
steps=[]
for p in range(len(catalog)):
 for k in range(p+1,min(p+3,len(catalog))+1):
  steps.append([p,k,catalog[p:k],[catalog[:p],-1],
                [catalog[:k],-1] if k<len(catalog) else [[],{'slot':'issue'}]])
spec=dict(role='warehouse-station',done=len(catalog),arity=2,clock='integer',steps=steps)
target=Path(__file__).resolve().parents[1]/'effect_actor.py'
os.execv(sys.executable,[sys.executable,'-I',str(target),json.dumps(spec,sort_keys=True),sys.argv[2]])
