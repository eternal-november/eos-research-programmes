# Native SubT readiness and the freshness boundary

Retrieve both upstream files exactly from INPUTS.tsv into this directory.
Run sh replay.sh and compare its stdout to EXPECTED.txt. Requirements:
Python 3, a C++17 compiler named g++, and a POSIX shell. The script extracts
and compiles selected exact function bodies from both pinned upstream files.
Presence.lean was checked with Lean 4.36 and Mathlib. See the TeX note for
the exact observational surface, assumptions, costs, and residual claims.

The native code runs in a serial shim. The callback that accepts and records
a test packet is a stand-in for RF and transport; neighbor and breadcrumb
effects are outside the experiment. No stock readiness index, complete
concurrent hook, strict freshness interface, or I1 acceptance is claimed.
