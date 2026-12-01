"""Attach the pinned cave replay's role port to the canonical stack."""
from pathlib import Path
from contextlib import contextmanager
import sys
from importlib.util import spec_from_file_location,module_from_spec
from exchange import installed

sources=Path(sys.argv.pop(1)).resolve()
sys.path.insert(0,str(sources))
# The pinned physical assay independently imports its own module called
# replay. Give this outer coordinator a distinct import identity.
spec=spec_from_file_location('_canonical_cave_fixture',sources/'replay.py')
replay=module_from_spec(spec)
sys.modules[spec.name]=replay
spec.loader.exec_module(replay)
original=replay.child
if sys.argv[4] not in ('fixed','move','split','third'):
    raise ValueError('outside canonical cave profiles')

@contextmanager
def route(folder,role,args):
    port=installed('cave',folder,args) if role=='dispatch' else original(folder,role,args)
    with port as call:yield call

replay.child=route
replay.main()
