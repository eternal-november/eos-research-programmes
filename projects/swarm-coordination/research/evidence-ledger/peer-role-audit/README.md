# Recent actor-information audit and confirmed residual handoff

[Audit scope, findings and charged peer recheck](Role_Evidence_Audit.tex).
The audit covers #1350 through #1362, not every test. It distinguishes
scoring from execution and observes a missing confirmation channel.

Stage the 37 inputs in the parent #1350 `SOURCES.tsv`, and the exact
eight parent files in `PARENTS.tsv`, beside this replay. The checked
archive is ready to run with `sh reproduce_confirmation.sh` (Python,
SQLite, Git and a C++17 compiler). No contract amendment or broader
decentralized acceptance claim.
