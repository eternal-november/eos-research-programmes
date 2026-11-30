#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
o=$(mktemp); trap 'rm -f "${o}" native' EXIT
python3 -B debit.py ./native > "$o"
diff -u EXPECTED.txt "$o"
cat "$o"
python3 -B live.py ./native > "$o"
diff -u EXPECTED_MISSION.txt "$o"
cat "$o"
