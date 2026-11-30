# Project the joint deadline before applying a local barrier check

Read Joint_Deadline.tex for the exact interface and its comparison with
Breeden and Panagou's active constraint check. This is a three-center
ordered-rail port, not their quaternion example transplanted as a robot
controller. The mathematical projection has arbitrary finite dimension;
only the three-input control check uses the original author's C code.

For a run, retrieve the exact source named by SOURCE_PINS.tsv from
[the pinned author repository](https://github.com/jbreeden-um/phd-code/tree/71982ca53deafe552e3524321e18c1fb1341c865/2023/ACC%20Multiple%20Control%20Barrier%20Functions).
The code is not redistributed here. Populate source/box2d and source/BOX_PINS.tsv
from the pinned rail fixture as in the previous formation comparison.
Run `sh reproduce.sh /path/to/author-source` with gcc, g++, Git, Python, SciPy.
Expected output includes two actual achieved trajectories and a blocked proposal.
