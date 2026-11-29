# Separately owned brake execution and recovery evidence
Materialize the three exact source files from INPUTS.tsv (destination,
repository, revision, path, Git blob). The scripts use Python 3, SQLite
and Git. The subprocess replay can take a few minutes.

    sh replay.sh | cmp EXPECTED.txt -

The observation, direct reference, gap envelope and transfer are scoped
to the three-history held-in simulator family. Nothing asserts an external
sensor qualifies or is on time. Sensor_Profile.lean checks the finite
coding obstruction and sufficiency under Lean 4.36.0 with Mathlib.
