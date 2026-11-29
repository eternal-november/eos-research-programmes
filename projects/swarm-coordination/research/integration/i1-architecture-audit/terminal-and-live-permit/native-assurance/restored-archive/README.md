# Restored read-side coverage after a physical fence

Run `sh result/replay.sh actuator administration transfer lifetime` from the capsule root. It verifies pinned source bytes and both checked outputs. The Lean 4.36 file proves the exact negative-coverage test; the source replay composes that test with real simulator process exits and SQLite read-side restores. The actuator is never rolled back. Source scope and complete cut export are trusted fixture guarantees, not a storage attestation protocol.

The source fixture distinguishes `paid` (the named old effect occurred), `absent` (the old effect cannot occur and did not occur), and `wait` (no justified terminal answer). It does not reconstruct an original reply body. On terminal absence only, the independently granted successor executes the outstanding effect. On wait, it leaves the duty unresolved unless already settled on the inaccessible source. The useful separate stop finishes in all arms.
