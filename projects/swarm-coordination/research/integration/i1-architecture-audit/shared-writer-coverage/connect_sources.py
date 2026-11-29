"""Instrument separately versioned source adapters at the shared writer port."""
from pathlib import Path
import os
root=Path(os.environ['I1_PINNED_ROOT'])
# Generate the old three-arm test normally first. Add only a monitoring tap
# before legacy imports in both separate drivers. Controller reads are not
# changed and the original full native sources stay separate.
for source,mark in [
    (root/'chain'/'comparison.py', 'from reporting import Query,Exact,confirm,init,export,report_status'),
    (root/'online'/'comparison.py', 'from bridge import Atom,Bridge,Edge,Move')
]:
    s=source.read_text()
    assert s.count(mark)==1
    # For the warehouse adapter online imports the shared report first but
    # its confirmation function is not used at the warehouse effect port.
    if source.parent.name=='online':
        s=s.replace(mark,mark+'\nfrom writer_tap import install,monitor\ninstall()\nconfirm=monitor')
    else:
        s=s.replace(mark,'from writer_tap import install\ninstall()\n'+mark)
    source.write_text(s)
