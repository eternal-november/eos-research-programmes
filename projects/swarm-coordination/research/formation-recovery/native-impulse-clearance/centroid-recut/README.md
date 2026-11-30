# Actuator changes during native formation recovery

Both bodies move. The actuator that survives after the first brake changes
the centroid displacement required to recover the same formation. A second
switch after a real committed return pulse can invalidate the old finish.
The actual motion is checked through every substep; a safe-looking endpoint
alone is not used to certify the command.

Read Centroid_Recut.tex for the exact identities, original and amended
authority scopes, and the bounded fallback. Run sh reproduce.sh with Python
3, Git, and C++17 compiler, supplying BOX_PINS.tsv and PINS.tsv source inputs.
