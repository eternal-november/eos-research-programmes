"""Persist intent before issuing a subprocess command. No ACK after lost response."""
from pathlib import Path
import json,os,subprocess,sys,sqlite3
if __name__=="__main__":
    journal,plant,claim,erased,point=sys.argv[1:]
    with sqlite3.connect(journal) as d:
        d.execute("pragma synchronous=full")
        d.executescript("create table sent(claim text); create table replies(result text);")
        d.execute("insert into sent values(?)",(claim,))
    p=subprocess.run([sys.executable,"-B",str(Path(__file__).with_name("inputs")/"authoritative_plant.py"),
        plant,"issue",claim,erased,point],capture_output=True)
    assert p.returncode==(81 if point=="before" else 82) and not p.stdout and not p.stderr
    os._exit(73)
