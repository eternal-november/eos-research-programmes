#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
from=$(cd "${1:?pass original staged OMRS and transport pins}" && pwd)
early=$(cd "${2:?pass staged early qualification source}" && pwd)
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
test "$(git hash-object "$early/early.py")" = "$(cat "$here/EARLY.sha")"
cp crash_adapter.py "$scratch/"
cd "$scratch"
sh transport/build.sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
PYTHONPATH="$early" python3 -B "$here/replay.py" "$scratch" > "$scratch/predicates.jsonl"
python3 -B "$here/verify_transport.py" "$scratch" "$scratch/predicates.jsonl" > "$scratch/summary.json"
cmp "$here/EXPECTED.json" "$scratch/summary.json"
cat "$scratch/summary.json"
