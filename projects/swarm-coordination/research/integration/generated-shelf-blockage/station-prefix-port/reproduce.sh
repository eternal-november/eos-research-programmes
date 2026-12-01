#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
src=$(cd "${1:?stage original MRWS, manifests, and previous wrappers}" && pwd)
radio=$(cd "${2:?stage original native radio adapter and source pins}" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
(
 cd "$src/simu"
 sha256sum -c "$src/mrws-blocked-source/source.sha256"
)
while IFS="$(printf '\t')" read -r root p sha; do
 case "$root" in mrws) candidate="$src/$p";; radio) candidate="$radio/$p";; *) exit 1;; esac
 test "$(git hash-object "$candidate")" = "$sha"
done < "$here/REUSE.tsv"
cp -a "$radio" "$scratch/transport"
sh "$scratch/transport/build.sh"
cd "$src"
PYTHONHASHSEED=0 PYTHONPATH=simu python3 -B "$here/replay.py" "$src" "$scratch/transport" > "$scratch/actual.jsonl"
python3 -B "$here/verify.py" "$scratch/actual.jsonl" > "$scratch/summary.json"
cmp "$here/EXPECTED.json" "$scratch/summary.json"
cat "$scratch/summary.json"
