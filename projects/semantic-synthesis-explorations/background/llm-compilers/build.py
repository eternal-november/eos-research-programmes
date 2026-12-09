#!/usr/bin/env python3
"""Export the evidence register, validate cross-references, and render the review.

Requires Python 3.10+; PDF rendering additionally requires Pandoc and XeLaTeX.
No model calls or external source retrieval are performed.
"""
import argparse
import collections
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / 'evidence'

def read(name):
    return json.loads((EVIDENCE / (name + '.json')).read_text())

def flatten(value):
    if value is None:
        return ''
    return json.dumps(value, ensure_ascii=False) if isinstance(value, (list, dict)) else value

def export_tsv(name):
    rows = read(name)
    columns = list(dict.fromkeys(key for row in rows for key in row))
    with (EVIDENCE / (name + '.tsv')).open('w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=columns, delimiter='\t')
        writer.writeheader()
        writer.writerows({key: flatten(row.get(key)) for key in columns} for row in rows)

def bibtex_escape(text):
    # Keep Unicode names; BibLaTeX/Biber supports them. Protect literal TeX controls.
    return str(text).replace('\\', '\\textbackslash{}').replace('&', '\\&').replace('%', '\\%').replace('_', '\\_').replace('#', '\\#')

def export_bibliography(studies):
    entries = []
    for r in studies:
        authors = r['authors'] if isinstance(r['authors'], list) else [r['authors']]
        fields = {'title': '{' + bibtex_escape(r['title']) + '}',
                  'author': bibtex_escape(' and '.join(authors)),
                  'year': r['year'], 'howpublished': bibtex_escape(r['publication']),
                  'url': r['url'],
                  'note': bibtex_escape(f"Evidence ID {r['id']}; {r['scope']}; {r['source_depth']} examination; accessed 2026-12-09")}
        if r.get('doi'):
            fields['doi'] = r['doi']
        entries.append('@misc{' + r['key'] + ',\n' + ',\n'.join(f'  {key} = {{{value}}}' for key, value in fields.items()) + '\n}')
    (ROOT / 'references.bib').write_text('\n\n'.join(entries) + '\n')

def validate(check_links=True):
    studies, counts = read('studies'), read('counts')
    required = {'id', 'key', 'title', 'authors', 'year', 'publication', 'status', 'url', 'scope', 'family', 'model_role', 'generated_artifact', 'consumer', 'correctness_oracle', 'evaluation', 'main_result', 'limitations', 'source_depth', 'evidence_locator', 'discovery_route'}
    for r in studies:
        assert required <= r.keys(), (r.get('key'), required - r.keys())
        assert r['url'].startswith(('https://', 'http://')), r['key']
        assert r['scope'] in {'Direct','Enabling','Adjacent','Context'}, r['key']
        assert r['source_depth'] in {'full-text','abstract','metadata'}, r['key']
    for field in ['id','key','url']:
        assert len({r[field] for r in studies}) == len(studies), ('duplicate', field)
    assert len(studies) == counts['records']
    assert dict(collections.Counter(r['scope'] for r in studies)) == counts['scope']
    assert dict(collections.Counter(r['source_depth'] for r in studies)) == counts['reading_depth']
    assert len(read('search-log')) == counts['search_log_entries']
    assert len(read('seed-screen')) == counts['seed_screen_entries'] == 210
    assert len(read('kernel-catalogue')) == counts['kernel_catalogue_entries'] == 300
    ids = {r['id'] for r in studies}
    for name in ['seed-screen','kernel-catalogue','screening-decisions']:
        assert all(not r.get('matched_id') or r['matched_id'] in ids for r in read(name)), name
    text = (ROOT / 'review.md').read_text()
    anchors = re.findall(r'^### (C\d{3})$', text, re.M)
    links = re.findall(r'\[(C\d{3})\]\(#c\d{3}\)', text)
    assert len(anchors) == len(studies) and set(anchors) == ids
    assert set(links) <= ids
    assert not re.search(r'\{\{\w+\}\}|\[@[\w-]', text), 'Unresolved placeholder or citation'
    for file in (['README.md','REVIEW_PROTOCOL.md','DATA_DICTIONARY.md'] if check_links else []):
        if not (ROOT / file).exists():
            continue
        for target in re.findall(r'\]\(([^)]+)\)', (ROOT / file).read_text()):
            if not target.startswith(('https://','http://','#')):
                assert (ROOT / target.split('#')[0]).exists(), (file, target)
    return studies

def checksums():
    files = sorted(p for p in ROOT.rglob('*') if p.is_file() and p.name != 'checksums.json' and '__pycache__' not in p.parts and 'node_modules' not in p.parts)
    values = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    (ROOT / 'checksums.json').write_text(json.dumps(values, indent=2) + '\n')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pdf', action='store_true', help='Regenerate TeX and PDF from review.md')
    parser.add_argument('--check', action='store_true', help='Validate only; do not rewrite exports')
    args = parser.parse_args()
    studies = validate(check_links=args.check)
    if not args.check:
        for name in ['studies','seed-screen','kernel-catalogue','search-log','screening-decisions','kernel-catalogue-resources']:
            export_tsv(name)
        export_bibliography(studies)
        if args.pdf:
            base = ['pandoc','review.md','--standalone','--toc','--number-sections','--pdf-engine=xelatex']
            subprocess.run(base + ['-o','review.tex'], cwd=ROOT, check=True)
            subprocess.run(base + ['-o','llms_in_compiler_frameworks.pdf'], cwd=ROOT, check=True)
        checksums()
    print(json.dumps({'validated_records': len(studies), 'scope': read('counts')['scope'], 'reading_depth': read('counts')['reading_depth'], 'fresh_experimental_replication': False}, indent=2))

if __name__ == '__main__':
    main()
