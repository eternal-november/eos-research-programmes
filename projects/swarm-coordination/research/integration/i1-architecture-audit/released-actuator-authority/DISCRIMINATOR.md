# Cross-source seam: still-executable authority across a second owner crash

Test fixed before replay. Keep the earlier invariant rather than port warehouse
cell heuristics: a released distinct-key action is still a lawful continuation,
and replacing the coordinator's O grant must not erase it. Switch to the existing
independently committing two-body brake process. At the first recovered slot,
both cases should execute the same signed physical pulse, but the selected
authority and named effect must differ. Preserve that binding with a local
write-ahead intent despite the executor dying before the native effect or after
its separate commit minus the receipt. Retrying must not execute another native
pulse at that slot. A matched direct recovery given the same producer-side
queue, intent and native ledger has the same powers. Negative seam: if another
lawful writer can submit the exact same raw slot/generation/action around the
intent, the native ledger alone cannot attribute its effect. Test that as a
matched counterexample; do not claim unmodified native command admission
excludes outside writers. This is a civil simulator development transfer.
