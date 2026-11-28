from pathlib import Path
s=Path("sampled.cpp").read_text()
a=s.index("struct Answer")
Path("sampled.inc").write_text(s[:a])
