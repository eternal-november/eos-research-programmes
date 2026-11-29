# Bounded observation-preserving live update

Run sh replay.sh SOURCE CASCADE FIXED LIFE. INPUTS.tsv gives exact original
commits and file roles. SOURCE also requires the upstream files in its
SOURCE.tsv. The project archives include all four input directories. This
needs Python 3 with NumPy, git, a C++17 compiler called g++, and a POSIX
shell. It extracts and compiles selected source code; it does not run a
full Gazebo world, transport, RF, or hardware.

bridge.py is the bounded predecessor implementation. Its state is a
support set of concrete states with old/independent owed service and
switch/allowance monitors. Rules adapters supply actual causal outcomes
and declarations; they do not share proof-side facts unnecessarily.
Settled histories must either be known terminal together, or the
plant adapter must provide safe padding while other histories continue.
No proved whole-system wall-clock, unbounded horizon, or completeness
for general partial-observation GR(1) is claimed.

Bridge.lean checks bounded narrowing and early-stop rejection. The TeX
note separates licensed source data from a stipulated early disclosure
or solver-readiness time, and gives the direct comparators. Neither
fixture is an independent I1 trial.
