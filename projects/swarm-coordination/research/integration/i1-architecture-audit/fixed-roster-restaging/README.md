# Fixed-roster restaging before a blockage reveal

Run `sh replay.sh /path/to/pinned-source /path/to/pinned-cascade`
from any directory. Requires Python 3 + NumPy, and git hash-object.
INPUTS.tsv specifies the repo, commit, relative path and Git blob for each
reference. Read the pinned rware-observation-cut SOURCE.tsv for its deeper
inputs. The harness uses the exact selected upstream motion and dict-observation
paths. The first restaging cut excludes a follower moving into the same component
as the departing obstruction, within the input graph shim's documented domain.

The first line of EXPECTED.txt checks sixteen native fixed-roster histories.
The second checks every admissible up-to-three-command schedule for either first
blockage across the next pre-reveal cut. A perfect late oracle tests the strongest
post-reveal choice; the split per-world optimum is attained only if the future
can be distinguished before committing restaging. Counts are schedules, not a
count of distinct physical states. The three translations exclude the subsequent
settling move, the five restaging clock cuts and environment actor motions.

Restaging.lean checks the two-coordinate budget law in Lean 4.36/Mathlib.
The TeX note gives the general invariant and transport conditions. This is a
held-in simulator transfer on a fixed finite board, not independent acceptance,
a performance gain over matched direct execution, or a universal fault handler.
