# Dispatch against a physical contact that can change before settlement

[Scope and assumptions](Relay_Order.tex). Stage all 92 Git-pinned source files
in `RELAY_SOURCES.tsv`, then run `sh reproduce_relay.sh <staging-directory>`.
The cold archive includes the staging inputs. The authored event trace is
private to the simulation driver. The receiver layout and static map support
are separate public inputs; the actor gets locally qualified evidence and
authorized roles, not the assessor's world or event order.
