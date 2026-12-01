#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
from=$(cd "${1:?pass staged OMRS and transport}" && pwd)
early=$(cd "${2:?pass staged early bridge replay}" && pwd)
coherent=$(cd "${3:?pass staged local-control replay}" && pwd)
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
while IFS="$(printf '\t')" read -r root p h; do
    case "$root" in upstream) home="$from";; early) home="$early";; local) home="$coherent";; *) exit 1;; esac
    test "$(git hash-object "$home/$p")" = "$h"
done < "$here/REUSE.tsv"
cp crash_adapter.py "$scratch/"
cd "$scratch"
sh transport/build.sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export PYTHONPATH="$coherent:$early"
python3 -B "$here/charged.py" "$scratch" > "$scratch/main.jsonl" &
a=$!
python3 -B "$here/charged.py" "$scratch" --amend > "$scratch/amend.jsonl" &
b=$!
wait "$a"; wait "$b"
python3 -B "$here/verify.py" "$scratch/main.jsonl" "$scratch/amend.jsonl" > "$scratch/summary.json"
cmp "$here/EXPECTED.json" "$scratch/summary.json"
cat "$scratch/summary.json"
