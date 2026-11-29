"""Build a source-scoped overlay, not a new fixture."""
from pathlib import Path
p=Path(__file__).with_name('native-657')
s=(p/'replay.py').read_text()
old="""    good=local(exact_dependency) if disclose else None
    exact_local=(not exact_dependency) if disclose else False"""
new="""    # Only the native issuer's scope-qualified bit reaches the observer.
    # The following direct comparison may inspect the actual source-only
    # row, never an extra runtime input to the decision.
    from appointed_cut import available
    finding=available(receiver,exact_dependency if disclose else None,
                      oldmask,frozen,need)
    good=finding.positive
    exact_local=(not exact_dependency) if disclose else False"""
assert s.count(old)==1
s=s.replace(old,new)
old='    status="unresolved" if not disclose else ("compatible" if good else "incompatible")'
assert s.count(old)==1
s=s.replace(old,'    status=finding.status')
(p/'replay_observed.py').write_text(s)
