#!/bin/sh
set -eu
cd "$(dirname "$0")"
cave=$(CDPATH= cd -- "$1" && pwd)
check() {
    test "$(git hash-object "$cave/$1")" = "$2"
}
check radio_io.py e626d0d5fb17d4d348c9e33a6e8b14d9de05b3be
check native.cpp fc8496e1e6ffa447367fd4535593b92d95e2b11d
check build.sh 5e8606815c560d79196d41f2c1cc3f86ccdf8b19
check PINS.tsv addccedf22097ec62aa8fb3605260bb0a0b15499
sh "$cave/build.sh"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 -B charged_disclosure.py "$cave" > "$out"
cmp expected.txt "$out"
cat "$out"
