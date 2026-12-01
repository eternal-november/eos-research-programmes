#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
from=$(cd "${1:?pass staged OMRS and transport pins}" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cd "$from"
while IFS="$(printf '\t')" read -r p h; do
    test "$(git hash-object "$p")" = "$h"
    install -D "$p" "$scratch/$p"
done < UPSTREAM.tsv
while IFS="$(printf '\t')" read -r p repo revision where h; do
    test "$(git hash-object "$p")" = "$h"
    install -D "$p" "$scratch/$p"
done < TRANSPORT.tsv
test "$(git hash-object crash_adapter.py)" = "$(cat "$here/ADAPTER.sha")"
cp crash_adapter.py "$scratch/"
cd "$scratch"
sh transport/build.sh
OPENBLAS_NUM_THREADS=1 python3 -B "$here/qualified_replay.py" "$scratch" > "$scratch/log"
cmp "$here/EXPECTED.jsonl" "$scratch/log"
cat "$scratch/log"
