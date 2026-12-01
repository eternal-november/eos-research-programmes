from pathlib import Path
from hashlib import sha1
data=Path("UnackedRpcResults.upstream").read_bytes()
assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()=="ebcee3c25f02761e0b6aba86813339e62e11f3f5"
text=data.decode()
start=text.index("bool\nUnackedRpcResults::Client::hasRecord")
stop=text.index("/**",text.index("    len = newLen;",start))
Path("client.inc").write_text(text.split("#include",1)[0]+text[start:stop])
