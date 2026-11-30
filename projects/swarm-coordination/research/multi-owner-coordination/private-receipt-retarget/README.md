# Receiver-local repair after a debit without a receipt

This R5 continuation starts from the [held tandem trigger](https://github.com/eternal-november/eos-research-programmes/pull/1248).
It tests whether a private receiver can preserve a retry, a stop,
and two independent reports without revealing receipt status to the
sender. The original receipt worker exits before or after durable commit
while the broker continues independently. The retry, actual charge,
fresh grant check, and physical stop run in order.

See `Retargeting.tex` for the local-view obstruction and exact
one-cut special case. A distinct ingress is charged, not free.
The scoped direct controller ties. No field guarantee or contract
closure is claimed.

Restore the exact native dependencies from `PINS.tsv` and
`BOX_PINS.tsv`, then run `sh reproduce.sh`.
