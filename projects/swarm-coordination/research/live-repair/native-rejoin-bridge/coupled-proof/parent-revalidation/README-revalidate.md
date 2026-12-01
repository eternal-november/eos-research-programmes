# Receiver-initiated revalidation in the coupled-proof replay

Parent: [#1389](https://github.com/eternal-november/eos-research-programmes/pull/1389).
The held-out R2 dependency-change/invalidation gate remains open.

Stage the same files listed in the parent `COUPLED_PINS.tsv` and that
manifest, under their local names, beside this directory's files. The
packaged version already contains them. Run `sh reproduce_revalidate.sh`.
The entry point compares each required file with its pinned Git blob SHA
before compiling the original broker excerpts and replaying the matrix.
It needs Python 3, Git and a C++17 compiler; it does not need Gazebo or a GPU.

The receiver can try a paid request for a missing parent receipt after
a bundled refresh fails. A response may complete the receiver's evidence
but cannot certify the retained scope. The effect writer still checks its
current generation, including after an address returns to its old value.
Compare with an ordinary replay of the same adaptive protocol, both
fixed split orders, fixed bundling, and an eager separate response in
addition to bundling. All radio debits are native; geometric link erasures,
event cuts and the admissible generation tokens are fixture inputs.
