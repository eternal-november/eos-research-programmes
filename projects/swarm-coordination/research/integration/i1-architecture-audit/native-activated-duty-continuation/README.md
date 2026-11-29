# Native continuation of a newly activated warehouse duty

Use the native directory from the exact #1103 held-in source-chain
archive. A reproducible clean directory contains the four original
native_source.py, isolated.py, controller.py, and search.py files,
plus this directory’s pilot.py, EXPECTED.txt, and SOURCE.sha256.
Copy the exact #1105 verify.py blob b00637ac84e403cb0adee44ee55a4487731bb6e5
into that directory under the name source_frontier_base.py.
Run sha256sum -c SOURCE.sha256 and then
OPENBLAS_NUM_THREADS=1 python3 -B pilot.py | diff -u EXPECTED.txt -.
Requirements: Python 3 and NumPy. The original unmodified native
source and frozen #968 planner/search code are checked by digest.

The portable combined result also reruns the independently pinned
prior-selector-evidence.zip (see PRIOR.sha256) through its cold.sh,
checking that work in this declared development family does not
replace the #1106 warehouse/brake confirmation tests. There is no
private selected case in these inputs.
