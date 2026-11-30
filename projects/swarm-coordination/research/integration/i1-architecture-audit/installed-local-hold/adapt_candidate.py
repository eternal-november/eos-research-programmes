from pathlib import Path
p=Path("yard/radio/cascade.cpp")
s=p.read_text()
pieces=[
("int requested,deadline;std::string world2,world3;","int requested,deadline,scope2;std::string world2,world3;"),
("requested>>deadline>>world2>>world3","requested>>deadline>>world2>>world3>>scope2"),
("const bool timely=delivered=='a'||(delivered=='b'&&cut==2);","const bool timely=cut==2 && scope2>=3 && deadline>=3;"),
("if(ref==2 && deadline==3 && delivered=='a')requested=3;","assert(requested!=3);")]
for a,b in pieces:
    assert s.count(a)==1,a
    s=s.replace(a,b)
p.with_name("local_hold.cpp").write_text(s)
p=Path("yard/thru_dispatch.py")
s=p.read_text().replace('"radio/cascade"','"radio/local_hold"').replace(
 "plan=selected(seen,int(far),w.cap,w.due,bound)","plan=2").replace(
 "assert plan==exact(seen,int(far),w.cap,usable)","assert bound==1").replace(
 'p.stdin.write(f"{plan} {w.due} {a2[0]} {a3[0]}\\n")',
 'p.stdin.write(f"{plan} {w.due} {a2[0]} {a3[0]} {a2[2]}\\n")').replace(
 "assert (O,S,I,ref,spent,extra)==(1,plan,1,0,4*bool(plan),0)",
 """expect=bool(a2[0]=="Far" and a2[2]>=3 and w.due>=3 and int(far)+4<=w.cap)
        assert (O,S,I,spent,extra)==(1,2*expect,1,4*expect,0)
        assert bool(ref)==(not expect)""").replace(
 'effect(parent/"sink",S,expiry[seen],w.due,crash)',
 'effect(parent/"sink",S,a2[2],w.due,crash)').replace(
 "    completed(bool(paid),S,applied,bool(I))","")
assert 'scope2' in Path("yard/radio/local_hold.cpp").read_text()
assert '{a2[2]}' in s and '4*expect' in s
p.with_name("local_trial.py").write_text(s)
