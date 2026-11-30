#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
o=$(mktemp); trace=$(mktemp); trap 'rm -f "${o}" "${trace}" native' EXIT
python3 -B debit.py ./native > "$o"
diff -u EXPECTED.txt "$o"
cat "$o"
python3 -B live.py ./native "$trace" > "$o"
diff -u EXPECTED_MISSION.txt "$o"
cat "$o"
python3 -B score.py "$trace"
