# Drive confirmation from two actual effect ports

Run sh replay.sh LEGACY BRAKE BRIDGE RADIO PARENT. All root inputs are in the
portable archive; PARENT is PR 993 and pins the layered physical brake,
typed report, bridge and SubT source files. This requires Python 3 with
SQLite, git, and g++ with C++17. Effect_Admission.lean targets Lean 4.36
and Mathlib.

Test branches use actual selected C++ broker and separate actuator calls
and real SQLite confirm transactions. The per-route path flag, logical
clocks, pre-shared token binding, custody, grant switch and one-unit hold
are authored test adapters. This experiment does not implement a
cryptographic network protocol, concurrent atomic receipt migration,
or full independent I1 acceptance.
