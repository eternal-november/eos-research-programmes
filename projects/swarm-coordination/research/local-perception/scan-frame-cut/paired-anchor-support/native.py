"""Pinned Nav2 callback, with explicit laboratory transform provider."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys
here=Path(__file__).resolve().parent
base=here.parent
def pick(name,needle):
    s=(base/"raw"/name).read_text()
    i=s.index(needle)
    return s[i:s.index('\n}',i)+2]
source=(base/"raw"/"tf_manager.hpp").read_text()
assert "target_frame, target_time, source_frame, source_time, fixed_frame," in source
with TemporaryDirectory() as d:
    td=Path(d)
    items=[(base/"prior"/"harness.inc").read_text(),
           "namespace nav2_collision_monitor {",
           pick("source.cpp","bool Source::sourceValid("),
           pick("source.cpp","bool Source::getTransform("),
           pick("scan.cpp","bool Scan::getSourceData("),
           "}",(here/"witness.inc").read_text()]
    (td/"run.cc").write_text("\n".join(items))
    run(["c++","-std=c++20","-Wall","-Wextra","-Werror","-o",td/"run",td/"run.cc"],check=True)
    run([td/"run"],check=True)
