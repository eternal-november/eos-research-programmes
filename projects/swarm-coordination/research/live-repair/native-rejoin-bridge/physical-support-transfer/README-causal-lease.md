# Physical support through the same R2 causal-cut receiver

Run `sh reproduce_causal_lease.sh <staged-sources>` using the local names in
`CAUSAL_LEASE_PINS.tsv`. The closed archive includes those 27 pins. The
entry point checks source blobs, builds the native broker excerpts, and
compares a full replay with the saved expected output.

The source adapter, not the receiver, translates host settlement, spare
docking and an actual exclusive term into causal records. See
[Causal_Lease_Transfer.tex](Causal_Lease_Transfer.tex) for qualification,
charged delivery, exact expiry and the matched controls. All tested
changes are development inputs, not an independent transfer trial.
