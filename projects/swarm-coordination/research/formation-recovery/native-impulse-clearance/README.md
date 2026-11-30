# Native impulse, paid evidence, and exact continuous restore deadline

This development fixture uses the unmodified pinned Box2D 2.4.1 library
plus the native SubT radio accounting harness. The same starting pose
can hide opposite post-impulse velocities. Clearance and an imposed
maximum formation range must both hold, and the formation must recover
its nominal separation and velocity by a fixed time. The exact
continuous result and the native substep checks are reported separately.

Run sh reproduce.sh with Python 3, Git and a C++17 compiler. BOX_PINS.tsv
and PINS.tsv list the exact auxiliary files. Read Observe_And_Brake.tex
for scope, rules, comparative derivation, and negative controls.
