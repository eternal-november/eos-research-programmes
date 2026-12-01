# Realizing one-track exclusion with native occupied ingresses

Stage the exact input blobs named in `PHYSICAL_PINS.tsv`, then run
`sh reproduce_physical_ports.sh <staging-directory>`. The archived
version contains the source paths. It checks the hashes, builds the
native broker and replays RWARE movement and direct matched control.
Requires Python and NumPy, Git and C++17.
See [Physical_Hold_Ports.tex](Physical_Hold_Ports.tex) for scope.
