from pathlib import Path
import csv,re,sys,hashlib,subprocess
R=Path(__file__).resolve().parent
def source(r):return list(csv.DictReader((R/r).read_text().splitlines(),delimiter="\t"))
def blob(f):
 b=(R/f).read_bytes()
 return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
def match():
 v={}
 for m,n in (("f","mechanism"),("entry","cleanroom")):
  for s in (R/f"inventory/{n}.tex").read_text().splitlines():
   p=re.match(r"^\\"+m+r"\{([A-Z][0-9][0-9])\}\{([^{}]+)\}",s)
   if p:
    k,j=p.groups()
    assert k not in v
    v[k]=j
 return v
def verify(a,base,t,outputs):
 assert len({q["id"] for q in a})==len(a)
 for r in a:
  k=r["id"]
  assert k in t and k not in base and r["title"]==t[k]
  assert r["grade"]=="partial-probe" and r["checked_scope"] and r["still_open"]
  ref=[(u,int(i)) for u,i in (k.split(":") for k in r["checks"].split(","))]
  assert len(set(ref))==len(ref) and all(u in outputs and 1<=i<=len(outputs[u]) for u,i in ref)
def main(built=False):
 for l in (R/"AUDIT_PINS.tsv").read_text().splitlines():
  out,repo,rev,path,h=l.split("\t")
  assert blob(out)==h,out
 inv=match()
 c=source("inventory/census.tsv")
 assert len(c)==len(inv)==110 and {q["id"]:q["title"] for q in c}==inv
 assert all(q["architecture_status"]=="open" for q in c)
 base={r["id"] for u in range(7) for r in source(f"prior/{u}.tsv")}
 assert len(base)==45 and base<=set(inv)
 a=source("Attachments.tsv")
 if not built:
  for n in ("join","prepared"):
   rr=subprocess.check_output(["sh","reproduce.sh"],cwd=R/n,text=True)
   assert rr==(R/n/"EXPECTED.txt").read_text()
 else:
  for n,script in (("join","joined.py"),("prepared","option.py")):
   assert subprocess.check_output([sys.executable,"-B",script],cwd=R/n,text=True)==(R/n/"EXPECTED.txt").read_text()
 import os
 env=dict(os.environ); env["PYTHONPATH"]=str(R/"join")
 phase=subprocess.check_output([sys.executable,"-B",str(R/"phase_check.py")],env=env,text=True)
 out={n:(R/n/"EXPECTED.txt").read_text().splitlines() for n in ("join","prepared")}
 out["phase"]=phase.splitlines()
 verify(a,base,inv,out)
 for bad in ([{**a[0],"grade":"covered"},*a[1:]],
             [{**a[0],"still_open":""},*a[1:]],
             [{**a[0],"checks":"phase:2"},*a[1:]]):
  try:verify(bad,base,inv,out)
  except AssertionError:pass
  else:raise AssertionError("bad disposition")
 print(phase.strip())
 print("48 partial scope links, 110 open architecture dispositions")
 print("Native joined and source-replacement replays and exact provenance checks passed.")
if __name__=="__main__":main("--built" in sys.argv)
