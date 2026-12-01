#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
src=$(cd "${1:?stage original MRWS and previously verified wrappers}" && pwd)
radio=$(cd "${2:?stage original native broker}" && pwd)
parent=$(cd "${3:?stage prior station replay}" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
(cd "$src/simu"; sha256sum -c "$src/mrws-blocked-source/source.sha256")
while IFS="$(printf '\t')" read -r root p sha; do
 case "$root" in mrws) candidate="$src/$p";; radio) candidate="$radio/$p";; parent) candidate="$parent/$p";; *) exit 1;; esac
 test "$(git hash-object "$candidate")" = "$sha"
done < "$here/REUSE.tsv"
cp -a "$radio" "$scratch/transport"
sh "$scratch/transport/build.sh"
cd "$src"
export PYTHONHASHSEED=0 PYTHONPATH=simu
python3 -B "$here/full.py" "$src" "$scratch/transport" "$parent" > "$scratch/full.jsonl"
python3 -B "$here/terminal.py" "$scratch/transport" > "$scratch/terminal.jsonl"
python3 -B "$here/verify.py" "$scratch/full.jsonl" "$scratch/terminal.jsonl" > "$scratch/summary"
cmp "$here/EXPECTED.json" "$scratch/summary"
cat "$scratch/summary"
