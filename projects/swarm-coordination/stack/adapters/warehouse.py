"""Attach the pinned warehouse evidence request to the same role port."""
from pathlib import Path
from contextlib import contextmanager
import sys
from exchange import installed

sources=Path(sys.argv.pop(1)).resolve()
sys.path.insert(0,str(sources))
import station
original=station.actor
supported=('fixed','nomove','transferred','ticket-lost','split-old','split-new','third-old','third-new')
station.BOOK={k:v for k,v in station.BOOK.items() if k in supported}

@contextmanager
def route(folder,role,*args):
    port=installed('warehouse',folder,args) if role=='dispatch' else original(folder,role,*args)
    with port as call:yield call

station.actor=route
station.main()
