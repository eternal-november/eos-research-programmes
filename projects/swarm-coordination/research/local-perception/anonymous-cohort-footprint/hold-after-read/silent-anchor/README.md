# Named movement with a one-bit pre-partition anchor

Stage the pinned blobs named in `SILENT_PINS.tsv` and run
`sh reproduce_silent.sh <staging-directory>`. The closed archive
contains the exact inputs. The script verifies the pins, compiles
the pinned SubT broker excerpts, checks the selected RWARE movement,
and compares both independent runtime traces against saved output.
Requires Git, Python with NumPy, and a C++17 compiler. See
[Silent_Anchor.tex](Silent_Anchor.tex) for the admitted hold and cuts.
