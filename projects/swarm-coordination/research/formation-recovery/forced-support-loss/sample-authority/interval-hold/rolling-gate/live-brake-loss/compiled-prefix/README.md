# Check the irreversible prefix before releasing a formation actuator

[Source interfaces and remaining scope](Prefix_Admission.tex). Stage the
27 Git pins in `PREFIX_SOURCES.tsv` and the 95 source files under `box2d/`
listed in `BOX_PINS.tsv`, then run `sh reproduce_prefix.sh <staging-dir>`.
The cold archive includes all staged files. Git, Python 3.10+, C++17 required.
