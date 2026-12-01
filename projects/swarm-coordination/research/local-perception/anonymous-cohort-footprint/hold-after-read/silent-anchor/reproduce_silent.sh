#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
staged=${1:-$here}
staged=$(cd "$staged" && pwd)
run=$(mktemp -d)
trap 'rm -rf "$run"' EXIT
unset PYTHONOPTIMIZE
while IFS="$(printf '\t')" read -r n repo ref path h; do
    test "$(git hash-object "$staged/$n")" = "$h"
    install -D "$staged/$n" "$run/$n"
done < SILENT_PINS.tsv
cp silent_anchor.py compiled_silent.py "$run/"
cd "$run"
cp broker-pins.tsv PINS.tsv
sh build.sh
PYTHONPATH="$run/plant:$run" python3 -B silent_anchor.py inputs > simple.stdout
PYTHONPATH="$run/plant:$run" python3 -B compiled_silent.py inputs > compiled.stdout
cmp "$here/SILENT_EXPECTED.txt" simple.stdout
cmp "$here/COMPILED_EXPECTED.txt" compiled.stdout
cat simple.stdout compiled.stdout
