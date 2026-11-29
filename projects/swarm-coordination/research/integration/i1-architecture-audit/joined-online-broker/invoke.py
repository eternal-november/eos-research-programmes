"""Public process boundary and JSON normalization."""
import json,subprocess,sys
from pathlib import Path
def normalize(x):
    return tuple(map(normalize,x)) if isinstance(x,list) else x
def invoke(db,op,*args):
    return json.loads(subprocess.check_output(
        [sys.executable,'-B',str(Path(__file__).with_name('worker.py')),str(db),op,*map(str,args)],text=True))
