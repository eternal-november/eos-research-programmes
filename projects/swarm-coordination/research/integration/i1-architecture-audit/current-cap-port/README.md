# Check whether an understood environmental amendment reaches motion

[Law, implementation boundaries, and S12 control](Current_Cap_Port.tex).
Uses the [existing live formation amendment](../../../joint-risk/formation-risk-amendment/README.md)
and the [frozen contextual admission code](../../i2/mobile-relay-held-source/TRANSACTIONAL_FOOTPRINT_README.md) with the four common pins in [COMMON_PINS.tsv](COMMON_PINS.tsv). Same raw received amendment,
different choice at the effect boundary.

Run `sh reproduce.sh "$CAVE_BROKER_SOURCE" "$FROZEN_COMMON_SOURCE" "$ERASURE_FACES_SOURCE"`.
The complete Space packet contains the broker archive and the exact common
and rail inputs. The rail instrumentation adds a position observation at
every command boundary and does not change the update law. Python 3 and
C++17 suffice.
