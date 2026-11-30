"""Cold-replay evidence, not a contract-acceptance oracle."""
from pathlib import Path
from subprocess import run
import csv,hashlib
R=Path(__file__).resolve().parent
def table(name):
    return list(csv.DictReader((R/name).read_text().splitlines(),delimiter='\t'))
def oid(p):
    z=p.read_bytes()
    return hashlib.sha1(f"blob {len(z)}".encode()+bytes([0])+z).hexdigest()

def disposition(registered,rows):
    assert len(rows)==len(registered)
    assert {r['gate'] for r in rows}==set(registered)
    for r in rows:
        assert r['evidence'] and r['remaining']
        # These are named positive development checks or openly partial.
        # No inferred closure merely because an assay reports success.
        assert r['evidence_state']==registered[r['gate']]
    return 'open'

def main():
    for l in (R/'PINS.tsv').read_text().splitlines():
        f,h=l.split('\t')
        assert oid(R/f)==h,f
    # Exact solver byte identity across document scopes and both adapters.
    code=[R/p/'search.py' for p in ('mask','policy','forward')]
    code += [R/p/'brake-bin'/'search.py' for p in ('policy','forward')]
    assert len({oid(p) for p in code})==1
    doc=(R/'contract.tex').read_text()
    for text in ("Inventory-wide fault-tolerance stack","positive integrated operating envelope",
                 "strongest applicable assembly","Independent selection of an additional compound case"):
        assert text in doc
    g=table('Gate.tsv');want={r['gate']:r['evidence_state'] for r in g}
    assert len(want)==12
    assert want['strongest_published']=='comparison_open' and want['independent_compound_trial']=='open'
    assert want['architectural_advancement']=='open' and want['inventory_dispositions']=='open'
    p=table('Scope.tsv'); scopes={r['family']:r for r in p}
    assert len(p)==len(scopes)==5
    assert all(r['not_in_scope'] and r['mandatory_window'] and r['checked_result'] for r in scopes.values())
    assert {r['source'] for r in p}=={'mask','policy','forward'}
    for l in table('Run.tsv'):
        d=R/l['dir']
        s=run(['sh',l['script']],cwd=d,capture_output=True,text=True,check=True)
        assert s.stdout==(d/l['expected']).read_text(),(l['dir'],s.stdout)
    assert disposition(want,g)=='open'
    modified=[{**r,'evidence_state':'accepted'} if r['gate']=='architectural_advancement' else r for r in g]
    try:disposition(want,modified)
    except AssertionError:pass
    else:raise AssertionError("unsupported acceptance")
    print("Three cold-pinned packages; identical search in both missions and all carried scopes.")
    print("Five scoped service profiles and twelve clause-level gates; base I1 remains open.")
    print("No promotion from developer replays to independent or established-comparator results.")
if __name__=='__main__':main()
