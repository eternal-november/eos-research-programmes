# Recheck the relation when a supplier changes

[Exact relation, old effect and F15 diagnostic](Relational_Expiry.tex).
Uses the same policy and pinned rail from
[formation risk](../../../joint-risk/formation-risk-join/README.md)
and the existing native broker fixture. The actual route owner changes
the path selected for a private report; the earlier station result does not change.

Run `sh reproduce.sh "$CAVE_BROKER_SOURCE" "$ERASURE_FACES_SOURCE"`.
Source-complete Space archive includes both. All timing and probability
claims are for the authored scope.

[Scoped inventory delta](Attachments.tsv) adds F15 here and S12 in the
[installed cap port](../current-cap-port/README.md). Run
`python3 -B audit.py "$JOINED_SOURCE_ATTACHMENTS"` after restoring the exact
[#1301 parent ledger and pins](../joined-source-attachments/README.md).
The count is 65 of 110 with a scoped link, not a full disposition.
