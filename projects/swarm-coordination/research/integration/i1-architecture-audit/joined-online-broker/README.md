# Online broker evidence for primitive warehouse recovery

Materialize each path in INPUTS.tsv using its repository, commit, path and Git blob. Then run `sh replay.sh`; it checks the pins and compares the result against EXPECTED.txt. Requires Python 3 with NumPy, SQLite, Git and a C++17 compiler. The broker extraction is limited to the selected native source; link availability is supplied by the fixture. See Joined_Recovery.tex for the envelope and result.
