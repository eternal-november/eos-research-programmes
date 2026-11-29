"""Inject a coordinator failure after a real committed carrier effect."""
import os
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"inputs"))
from worker_keyed import run
if __name__=="__main__":
    db,cmd=sys.argv[1:]
    assert run(db,"issue",["5",cmd,"2"])=="applied"
    os._exit(84)
