"""A routing audit, never an architecture acceptance oracle."""
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import sys
from collections import Counter

here=Path(__file__).resolve().parent
inputs=Path(sys.argv[1])
def pinned():
    out={}
    for name,rev,sha,path in (x.split('\t') for x in (here/'INPUTS.tsv').read_text().splitlines()):
        b=(inputs/name).read_bytes()
        assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==sha,name
        out[name]=b.decode()
    return out

def table(name):return list(csv.DictReader((here/name).read_text().splitlines(),delimiter='\t'))

def validate(s, routes, seams, out=None):
    rows=json.loads(s['ledger.json'])['inventory']
    raw={}
    for filename,macro in [('mechanism.tex','f'),('cleanroom.tex','entry')]:
        for line in s[filename].splitlines():
            m=re.match(r"^\\"+macro+r"\{([A-Z][0-9][0-9])\}\{([^{}]+)\}",line)
            if m:
                label,title=m.groups()
                assert label not in raw,label
                raw[label]=title
    assert set(rows)==set(raw) and len(raw)==110
    assert len(routes)==len(raw) and {x['id'] for x in routes}==set(raw)
    table={x['id']:x for x in seams}
    assert len(table)==len(seams)==11
    assert {x['primary_seam'] for x in routes}==set(table)
    links={}
    backward={x:[] for x in raw}
    for line in s['crosswalk.tsv'].splitlines():
        a,bs,reason=line.split('\t')
        assert a not in links and a in raw and reason
        links[a]=(bs.split(','),reason)
        for b in links[a][0]:
            assert b in raw and a!=b
            backward[b].append(a)
    assert len(links)==78
    for x in routes:
        ident=x['id']; r=rows[ident]
        assert raw[ident]==r['title'], ident
        # Do not reclassify or infer disposition from the presence of a study.
        assert r['architecture_status']=='open',ident
        assert r['scoped_support'],ident
        if ident in links:
            assert links[ident]==(r['related'],r['discriminator']),ident
        if 'reverse_related' in r:
            assert backward[ident]==r['reverse_related'],ident
        if out is not None:
            out.writerow([ident,raw[ident],r['roles'],x['primary_seam'],
                r['architecture_status'],';'.join(r['scoped_support']),
                ';'.join(r.get('related',[])),';'.join(backward[ident]),
                r.get('discriminator','Read the pinned cleanroom obligation text; no forward equivalence asserted.'),
                table[x['primary_seam']]['development_test']])
    return len(raw),len(links)

STATUS=('id','title','inventory_role','primary_seam','architecture_status',
        'scoped_leads','forward','reverse','source_discriminator','next_interface_test')
s=pinned();r=table('routes.tsv');m=table('seams.tsv')
o=io.StringIO();w=csv.writer(o,delimiter='\t',lineterminator='\n');w.writerow(STATUS)
assert validate(s,r,m,w)==(110,78)
if len(sys.argv)>2:
    dest=Path(sys.argv[2])
    dest.write_text(o.getvalue())
counts=Counter(x['primary_seam'] for x in r)
print('Inventory entries: 110; forward crosswalk rows: 78; scoped leads: 110; open dispositions: 110')
print('Primary seam route:',', '.join(f'{k}={v}' for k,v in sorted(counts.items())))
def rejects(data,routes,seams):
    try: validate(data,routes,seams)
    except AssertionError: return
    raise AssertionError('invalid census accepted')

rejects(s,r[:-1],m)
rejects(s,r[:-1]+[r[0]],m)
rejects(s,[{**r[0],'primary_seam':'unknown'},*r[1:]],m)
q=json.loads(s['ledger.json'])
q['inventory']['F50']['architecture_status']='recovered'
rejects({**s,'ledger.json':json.dumps(q)},r,m)
q['inventory']['F50']['architecture_status']='open'
q['inventory']['F50']['related'].pop()
rejects({**s,'ledger.json':json.dumps(q)},r,m)
q=json.loads(s['ledger.json'])
q['inventory']['I06']['reverse_related'].pop()
rejects({**s,'ledger.json':json.dumps(q)},r,m)
print('Six integrity and premature-promotion mutations rejected')
