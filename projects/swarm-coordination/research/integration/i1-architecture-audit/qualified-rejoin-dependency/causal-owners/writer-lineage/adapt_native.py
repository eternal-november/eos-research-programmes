"""Exercise an actual stock unregister/rebind while the other endpoint is split."""
from pathlib import Path
p=Path("radio/rejoin.cpp")
s=p.read_text()
edits=[
('  f.w.b.team->emplace("Far",far);','''  f.w.b.team->emplace("Far",far);
  // On a qualified consuming transfer, the new producer changes O
  // while S still has no receiver. Restore J's same radio object, not its
  // retired endpoint registration or a fresh budget.
  auto jold=f.w.b.team->at("J");
  assert(f.w.b.Unregister("J"));
  f.w.b.team->emplace("J",jold);
  assert(f.w.b.Bind("Far","O:7"));'''),
('  assert(f.w.b.Bind(shared?"J":"Far","S:7"));','  assert(f.w.b.Bind(shared?"Far":"J","S:7"));')]
# Late rebind is not exercised in this derivative; the first candidate
# occurrence of emplace is the source's original rejoin, not the control.
for a,b in edits:
    assert a in s
    s=s.replace(a,b,1)
(p.parent/"rotate.cpp").write_text(s)
