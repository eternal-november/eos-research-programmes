# A truthful loss notice has to reach the robot with the coupled decision

[Formation law, exact threshold and comparison](Notice_Recipient.tex).
This continues the [private-phase](../private-phase-certificates/README.md)
and [charged disclosure](../charged-disclosure/README.md) replays.
The included motion law is checked by the unchanged fixed-point rail
from [erasure faces](../erasure-faces/README.md), not a deployed robot.

Run `sh reproduce.sh "$CAVE_BROKER_SOURCE" "$ERASURE_FACES_SOURCE"`.
The wrapper checks the source blobs, rebuilds the broker and authored
rail, and compares the output. Use the source-complete Space pack if
the earlier directories are unavailable. See the proof for the
difference between a locally verified callback timeout in this
fixture and an unknown-delay network loss.
