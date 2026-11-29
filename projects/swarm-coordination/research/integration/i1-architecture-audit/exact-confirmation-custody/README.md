# Confirming a migrated old exact receipt without a fresh report

Run sh replay.sh LEGACY BRAKE BRIDGE RADIO. INPUTS.tsv gives the pinned
files and role roots. In addition, stage the sources named by BRAKE/INPUTS.tsv
and the source/ and session.cpp lines of RADIO/INPUTS.tsv. The portable
archive contains these inputs. Requires Python 3 with SQLite, git and g++
supporting C++17.

The exact physical brake and selected SubT wire call code are pinned.
Receipt retention, custody assignment, successor identity, codebook and
delivery/confirmation clocks are declared fixture adapters. The selected
SubT broker handles a 64-byte test receive epoch; path availability is
authored. No stock cryptographic authentication, cluster migration,
synchronized physical clock, RF field performance or independent I1
acceptance is claimed. Check Custody.lean in Lean 4.36/Mathlib.
