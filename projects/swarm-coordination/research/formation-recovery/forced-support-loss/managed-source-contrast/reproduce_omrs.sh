#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
unset PYTHONOPTIMIZE
while IFS="$(printf '\t')" read -r n sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    install -D "$source/$n" "$work/$n"
done < UPSTREAM.tsv
cp "$here/run_upstream.py" "$here/cut_audit.py" "$here/width_transfer.py" "$here/crash_adapter.py" "$here/handoff_replay.py" "$work/"
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    install -D "$source/$n" "$work/$n"
done < TRANSPORT.tsv
cd "$work"
sh transport/build.sh
export OPENBLAS_NUM_THREADS=1 PYTHONPATH="$work/src"
python3 -B cut_audit.py > actual.txt
cmp "$here/EXPECTED.txt" actual.txt
cat actual.txt
python3 -B width_transfer.py > width.txt
cmp "$here/WIDTH_EXPECTED.txt" width.txt
cat width.txt
python3 -B crash_adapter.py > crash.txt
cmp "$here/CRASH_EXPECTED.txt" crash.txt
cat crash.txt
python3 -B handoff_replay.py > handoff.txt
cmp "$here/HANDOFF_EXPECTED.txt" handoff.txt
cat handoff.txt
