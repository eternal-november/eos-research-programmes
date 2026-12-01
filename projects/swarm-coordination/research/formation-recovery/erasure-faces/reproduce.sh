#!/bin/sh
set -eu
cd "$(dirname "$0")"
envdir=$(CDPATH= cd -- "$1" && pwd)
test "$(git hash-object "$envdir/radio_io.py")" = e626d0d5fb17d4d348c9e33a6e8b14d9de05b3be
test "$(git hash-object "$envdir/native.cpp")" = fc8496e1e6ffa447367fd4535593b92d95e2b11d
test "$(git hash-object "$envdir/build.sh")" = 5e8606815c560d79196d41f2c1cc3f86ccdf8b19
test "$(git hash-object "$envdir/PINS.tsv")" = addccedf22097ec62aa8fb3605260bb0a0b15499
sh "$envdir/build.sh"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp separator.py erasure_faces.py rail_integration.py rail.cpp "$d"
"${CXX:-g++}" -std=c++17 -O2 -Wall -Wextra -Werror "$d/rail.cpp" -o "$d/rail"
{ python3 -B "$d/separator.py"
  python3 -B "$d/erasure_faces.py"
  python3 -B "$d/rail_integration.py" "$envdir"
} > "$d/actual"
cmp expected.txt "$d/actual"
cat "$d/actual"
