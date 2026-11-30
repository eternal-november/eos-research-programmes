# Admission of unordered reserve events

[Reserve segments](https://github.com/eternal-november/eos-research-programmes/pull/1242)
check a known event order. This extension checks all linear extensions
of a declared, source-qualified order and identifies when an authorized
deferral changes the required capacity. A chained capacity extension
tracks losses during a shrink even if the ending capacity is restored. The proof and comparison are
in `Unordered_Reserve.tex`.

Rebuild from exact `PINS.tsv`, `BOX_PINS.tsv`, and `PARENT_PINS.tsv`,
then run `sh reproduce.sh`. The native part uses measured mechanical
work from Box2D and native radio accounting; bank conversion, authority,
operation windows, and allowed schedule families are modeled.
