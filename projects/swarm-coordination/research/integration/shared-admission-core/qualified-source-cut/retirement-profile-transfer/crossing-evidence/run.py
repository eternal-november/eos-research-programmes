import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
source = Path(sys.argv[1])
pins = dict(line.split() for line in (here / "PINNED.tsv").read_text().splitlines())
for name, sha in pins.items():
    p = (source / name).read_bytes()
    assert hashlib.sha1(b"blob " + str(len(p)).encode() + b"\0" + p).hexdigest() == sha, name
with tempfile.TemporaryDirectory() as d:
    dst = Path(d)
    for name in ["inc/States.h", "inc/BasicGraph.h", "inc/ReservationTable.h", "src/ReservationTable.cpp"]:
        shutil.copyfile(source / name, dst / Path(name).name)
    common = (source / "inc/common.h").read_text()
    # Only ReservationTable is compiled: its unordered containers use std
    # equivalents; it does not use the Boost heap or hasher-dependent keys.
    common = "\n".join(line for line in common.splitlines()
                      if not line.startswith("#include <boost") and not line.startswith("using boost::heap"))
    common = common.replace("using boost::", "using std::")
    (dst / "common.h").write_text("#include <algorithm>\n#include <deque>\n#include <climits>\n"
                                "#include <unordered_set>\n#include <unordered_map>\n" + common)
    original = (source / "src/BasicSystem.cpp").read_text()
    start = original.index("void BasicSystem::update_initial_constraints(")
    stop = original.index("\n\n\nbool BasicSystem::check_collisions", start)
    (dst / "recent.inc").write_text(original[start:stop] + "\n")
    exe = dst / "test"
    subprocess.run(["g++", "-std=c++17", "-O2", "-Wall", "-Wextra",
                    "-Wno-sign-compare", "-Wno-deprecated-copy", "-Wno-unused-variable", "-I", str(dst),
                    str(here / "case.cpp"), str(dst / "ReservationTable.cpp"), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True)
