"""Verify the exact input tree before passing it to native build tools."""
from hashlib import sha256
from pathlib import Path
import sys
root=Path(sys.argv[1]).resolve()
manifest={}
for row in Path(__file__).with_name('STAGE.sha256').read_text().splitlines():
    expected,rel=row.split('  ',1)
    name=Path(rel).as_posix()
    if name in manifest or Path(name).is_absolute() or '..' in Path(name).parts:
        raise ValueError('invalid stage manifest')
    manifest[name]=expected
actual=set()
for p in root.rglob('*'):
    if p.is_symlink():
        raise ValueError('unexpected symlink in source stage')
    if p.is_file():
        actual.add(p.relative_to(root).as_posix())
if actual!=set(manifest):
    raise ValueError('missing or unexpected paths in source stage: '+str(sorted(actual^set(manifest))))
for rel,expected in manifest.items():
    if sha256((root/rel).read_bytes()).hexdigest()!=expected:
        raise ValueError('source digest mismatch: '+rel)
print(f'{len(manifest)} native and reference inputs verified')
