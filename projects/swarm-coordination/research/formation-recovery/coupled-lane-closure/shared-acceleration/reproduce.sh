#!/bin/sh
set -eu
export OPENBLAS_NUM_THREADS=1
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
if [ "$#" -eq 0 ]; then
  unzip -q "$here/source-1186.zip" -d "$w"
  (cd "$w"; sh build.sh)
  native="$w/native"
else
  native="$1"
fi
cd "$here"
python3 -B model.py > "$w/result"
python3 -B live.py "$native" >> "$w/result"
python3 -B profile.py >> "$w/result"
python3 -B profile_live.py "$native" >> "$w/result"
diff -u EXPECTED.txt "$w/result"
cat "$w/result"
