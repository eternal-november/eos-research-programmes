#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=$(cd "${1:?restored warehouse/cave-escrow stage}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
while IFS="$(printf '\t')" read -r path hash; do
 test "$(git hash-object "$base/$path")" = "$hash"
done < "$here"/REUSE.tsv
root=$base/warehouse
(cd "$root/mrws/simu"; sha256sum -c "$root/mrws/mrws-blocked-source/source.sha256")
cp -a "$root/transport" "$tmp/radio"
mkdir "$tmp/study"
cp "$here"/station.py "$here"/provider.py "$base"/cave-escrow/owner.py "$base"/cave-escrow/dispatch.py "$base"/cave-escrow/policy.py "$tmp/study/"
sh "$tmp/radio/build.sh"
(
 cd "$root/mrws"
 export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONHASHSEED=0 PYTHONPATH=simu
 python3 -B "$tmp/study/station.py" "$root/mrws" "$tmp/radio" "$root/station-prefix" "$root/gap"
) > "$tmp/raw.jsonl"
python3 -B "$here"/verify.py "$tmp/raw.jsonl" > "$tmp/checked.jsonl"
cmp "$here"/EXPECTED.jsonl "$tmp/checked.jsonl"
cat "$tmp/checked.jsonl"
