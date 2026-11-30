"""Adapter insertion only at the final sink call; policy source stays pinned."""
from pathlib import Path
s=Path("consume.py").read_text()
old='    decision = choose(belief)[0]\n'
body,sink=s.split(old,1)
assert sink.startswith('    if decision != "stop":') and body.count("def trial(")==1
Path("edge.py").write_text(body.replace("def trial(root, worlds, w, crash, control):",
                                        "def trial(root, worlds, w, terminal_handler):")
                          +old+'    return terminal_handler(decision, db, side, sink, reserve)\n')
