from pathlib import Path
s=Path("UnackedRpcResults.upstream").read_text()
names=[("bool","checkDuplicate"),("void","recordCompletion"),("void","recoverRecord")]
out=[s.split("#include",1)[0]]
for ty,n in names:
    start=s.index(ty+"\nUnackedRpcResults::"+n+"(")
    i=s.index("{",start);num=1
    while num:
        i+=1
        num += (s[i]=="{")-(s[i]=="}")
    out.append(s[start:i+1])
Path("top.inc").write_text("\n\n".join(out)+"\n")
