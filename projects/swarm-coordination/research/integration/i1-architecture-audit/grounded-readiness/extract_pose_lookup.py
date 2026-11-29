from hashlib import sha1
from pathlib import Path
b=Path("src0").read_bytes()
assert sha1(f"blob {len(b)}\0".encode()+b).hexdigest()=="e010ad0e8f58210137e92bdd5bf3c8866972e20e"
s=b.decode()
start=s.index("  auto updatePoseFunc = [&](const std::string &_name)")
end=s.index("  broker.SetPoseUpdateFunction(updatePoseFunc);",start)
Path("pose_lookup.inc").write_text(s[:s.index("*/")+2]+"\n"+s[start:end])
