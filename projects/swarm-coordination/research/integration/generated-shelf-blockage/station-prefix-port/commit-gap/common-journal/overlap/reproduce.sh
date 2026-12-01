#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
prior=$(cd "${1:?prior common journal dependency root}" && pwd)
w=$prior/warehouse
c=$prior/cave
i=$prior/interval
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
root="$scratch/results"
mkdir -p "$scratch/engine/mrws" "$root"
(cd "$w/mrws/simu"; sha256sum -c "$w/mrws/mrws-blocked-source/source.sha256")
while IFS="$(printf '\t')" read -r p file sha; do
 case "$p" in mrws) path="$w/mrws";; parent) path="$w/station-prefix";; radio) path="$w/transport";; *) exit 1;; esac
 test "$(git hash-object "$path/$file")" = "$sha"
done < "$w/gap/REUSE.tsv"
while IFS="$(printf '\t')" read -r file sha; do
 test "$(git hash-object "$prior/$file")" = "$sha"
done < "$here/REUSE.tsv"
cp "$here/effect_actor.py" "$here/overlap.py" "$i/scope_source.py" "$i/scope_writer.py" "$scratch/engine/"
cp "$prior/common/cave.py" "$scratch/engine/native_helpers.py"
cp "$prior/common/mrws/gap_actor.py" "$w/gap/full.py" "$w/gap/terminal.py" "$w/gap/gap_wire.py" "$scratch/engine/mrws/"
cp -a "$w/transport" "$scratch/radio"
sh "$scratch/radio/build.sh"
sh "$i/build_cave.sh" "$c" "$scratch/cave"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
(
 cd "$w/mrws"
 export PYTHONHASHSEED=0 PYTHONPATH=simu
 python3 -B "$scratch/engine/mrws/full.py" "$w/mrws" "$scratch/radio" "$w/station-prefix" > "$root/WAREHOUSE.jsonl"
 python3 -B "$scratch/engine/mrws/terminal.py" "$scratch/radio" > "$root/END.jsonl"
)&
warehouse=$!
jobs=
for scenario in slack changed-geometry; do
 card=public-known; [ "$scenario" = slack ] || card=public-changed
 for mode in disjoint-guaranteed same-slot ambiguous-present ambiguous-absent carved-present carved-absent observed-present observed-absent; do
  python3 -B "$scratch/engine/overlap.py" "$scratch/cave" "$c/$card.json" "$c/$scenario.json" "$mode" > "$root/$scenario-$mode.json" &
  jobs="$jobs $!"
 done
done
for a in $jobs; do wait "$a"; done
wait "$warehouse"
python3 -B "$here/verify.py" "$root" > "$scratch/out"
cmp "$here/EXPECTED.json" "$scratch/out"
cat "$scratch/out"
