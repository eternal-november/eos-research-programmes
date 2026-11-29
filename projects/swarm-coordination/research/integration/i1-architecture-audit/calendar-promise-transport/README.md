# Calendar amendment across independent writers
Run sh replay.sh in the complete Space archive. Otherwise materialize
prior_release.py from the exact #1113 check.py blob (see INPUTS.tsv)
and the two original files from the #1113 complete Space archive under
source/. The replay checks their hashes, then runs the writer and
live-source cases. Requires Python 3 and NumPy. No external service
or named-stack implementation is needed.
