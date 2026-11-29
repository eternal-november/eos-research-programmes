from pathlib import Path
import sys,subprocess,tempfile,shutil
H=Path(__file__).resolve().parent
R=Path(sys.argv[1]).resolve()
S=R/"graph-original"
with tempfile.TemporaryDirectory() as a:
    t=Path(a)
    for n in ("base.inc","replay.py","runner.inc"):
        shutil.copyfile(S/n,t/n)
    text=(S/"state_cases.inc").read_text()
    (t/"state_cases.inc").write_text(text[:text.index("\nint main(")]+(H/"birth_main.inc").read_text())
    subprocess.run([sys.executable,str(t/"replay.py"),str(R/"graph-raw")],check=True)
