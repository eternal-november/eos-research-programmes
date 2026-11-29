#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
while IFS="$(printf '\t')" read -r f repo rev path blob; do
  test "$(git hash-object "$1/$f")" = "$blob"
  cp "$1/$f" "$build/$f"
done < "$here/INPUTS.tsv"
mkdir "$build/source"
while IFS="$(printf '\t')" read -r f repo rev path blob; do
  test "$(git hash-object "$1/$f")" = "$blob"
  cp "$1/$f" "$build/$f"
done < "$build/INPUTS.tsv"
(
  cd "$build/source"
  python3 -B extract_radio.py
)
g++ -std=c++17 -O2 -Wno-return-type -I "$build/source" "$here/receiver.cpp" -o "$build/receiver"
OPENBLAS_NUM_THREADS=1 python3 -B "$here/composed.py" "$build" "$build/receiver"
