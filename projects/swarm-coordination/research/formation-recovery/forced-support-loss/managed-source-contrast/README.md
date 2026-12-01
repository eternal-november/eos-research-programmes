# Reproduce and audit the managed departure

Stage the paths in `UPSTREAM.tsv` from the original authors'
[`cb87f91` code pin](https://github.com/KTH-DHSG/constrained_omrs/tree/cb87f91aaaa4e652de043704ce4dfb989e10bcde).
Run `sh reproduce_omrs.sh <staged-root>`, or omit the argument in the
self-contained BSD-source archive. Requires Git, NumPy and Python 3.10+.
No ROS, Gazebo, or patched authors' module is used.
Read [Formation_Source_Scope.tex](Formation_Source_Scope.tex) before
interpreting the comparison.

`TRANSPORT.tsv` supplies the pinned simulated SubT broker fragment and
`reproduce_omrs.sh` builds it with a C++17 toolchain. The replay includes
the authors' planar and spatial point-mass scenarios, stationary continuation
with the original control law, and paired native receipt tests.
