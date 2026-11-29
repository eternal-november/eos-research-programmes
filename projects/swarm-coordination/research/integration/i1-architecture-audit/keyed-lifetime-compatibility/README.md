# A keyed credit bridge across a masked warehouse restart

Run sh replay.sh KEYED_NATIVE OBSERVATION_BRIDGE. INPUTS.tsv names the
exact repository inputs. Also materialize the selected upstream sources
listed in the parent KEYED_NATIVE/INPUTS.tsv. The archived portable tree
has native, bridge, run directories. Replay requires Python 3 with NumPy,
SQLite, git and C++17 g++. It uses real local process exit and simulated
RWARE physical effects under SQLite, not hardware or a full ROS run.

The optional live-side fixture modifies the selected parent transition
explicitly: it adds a turn at cut 4 and one move at cut 5 for the disjoint
D actor, with a new named receipt. The source transition and worker hashes
are checked before transformation. The two paired possible-history
subsets are part of the declared observer contract, not a claim that the
stock scheduler correlates the earlier key with the future side fault.
Compatibility.lean was checked in Lean 4.36 with Mathlib.
