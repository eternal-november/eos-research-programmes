"""Claim accounting, not acceptance. No extrapolation from replay stdout."""
from pathlib import Path
from collections import Counter
from subprocess import run
import csv,hashlib,io,json,re,sys
R=Path(__file__).resolve().parent

def table(p):
    return list(csv.DictReader(p.read_text().splitlines(),delimiter='\t'))
def blob(p):
    b=p.read_bytes()
    return hashlib.sha1(f'blob {len(b)}'.encode()+bytes([0])+b).hexdigest()

def inventory():
    v={}
    for path,macro in (("mechanism.tex","f"),("cleanroom.tex","entry")):
        for line in (R/"inventory"/path).read_text().splitlines():
            m=re.match(r"^\\"+macro+r"\{([A-Z][0-9][0-9])\}\{([^{}]+)\}",line)
            if m:
                k,t=m.groups()
                assert k not in v
                v[k]=t
    assert len(v)==110
    routes=table(R/"inventory/census.tsv")
    assert len(routes)==110 and {r['id']:r['title'] for r in routes}==v
    return routes

def checked_reports():
    out={}
    for r in table(R/"Replay_Package.tsv"):
        parent=R/r['package']
        want=(parent/r['expected']).read_text()
        p=run(["sh",r['script']],cwd=parent,capture_output=True,text=True,check=True)
        assert p.stdout==want,p.stdout
        out[r['package']]=want.splitlines()
    assert set(out)=={'claim','timed','transfer'}
    return out

def attach(routes,notes,proofs):
    ids={r['id'] for r in routes}
    assert len(ids)==len(routes)==110
    assert len({r['id'] for r in notes})==len(notes)
    assert all(r['id'] in ids for r in notes)
    assert all(r['architecture_status']=='open' for r in routes)
    by={}
    for row in notes:
        assert all(row.get(k) for k in ('checks','checked_at_this_scope','still_open'))
        refs=[(a,int(b)) for a,b in (t.split(':') for t in row['checks'].split(','))]
        assert len(set(refs))==len(refs)
        assert all(a in proofs and 0<b<=len(proofs[a]) for a,b in refs)
        by[row['id']]=row
    return [{**r,**{k:by.get(r['id'],{}).get(k,'') for k in
                  ('checks','checked_at_this_scope','still_open')}} for r in routes]

def main():
    for n,h in (l.split() for l in (R/'PINS.tsv').read_text().splitlines()):
        assert blob(R/n)==h,n
    routes=inventory()
    raw=table(R/'Scoped_Dispositions.tsv')
    reports=checked_reports()
    integrated=attach(routes,raw,reports)
    def reject(*args):
        try:attach(*args)
        except AssertionError:return
        raise AssertionError('invalid disposition accepted')
    reject(routes,raw+[raw[0]],reports)
    reject(routes,[{**raw[0],'still_open':''},*raw[1:]],reports)
    reject([{**routes[0],'architecture_status':'qualifies'},*routes[1:]],raw,reports)
    reject(routes,[{**raw[0],'checks':'claim:99'},*raw[1:]],reports)
    if len(sys.argv)>1:
        names=['id','title','inventory_role','primary_seam','architecture_status',
               'checks','checked_at_this_scope','still_open']
        with open(sys.argv[1],'w',newline='') as o:
            w=csv.DictWriter(o,names,delimiter='\t',lineterminator='\n',extrasaction='ignore')
            w.writeheader();w.writerows(integrated)
    assert [r['id'] for r in integrated if r['primary_seam']=='assurance' and r['checks']][:5]==[
        'A01','A02','A03','A04','A05']
    print(f"{len(integrated)} original inventory IDs; scoped bounds attached to {len(raw)}; no unsupported overall closure.")
    print("Three source-backed replay packages verified before attaching the scoped evidence.")
    print("Refuses missing residual scope, duplicated entries, unsupported promotion and absent test witness.")
if __name__=='__main__':main()
