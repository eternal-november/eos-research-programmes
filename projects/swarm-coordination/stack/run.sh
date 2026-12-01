#!/bin/sh
# Canonical bounded simulator build; Python assertions must remain enabled.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=$(cd "${1:?usage: sh run.sh /path/to/stack-source-stage}" && pwd)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=0
python3 -B "$here"/tests/contracts.py
python3 -B "$here"/tests/adapter_restart.py
python3 -B "$here"/verify_stage.py "$base"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch"/engine "$scratch"/cases "$scratch"/station
c=$base/cave-source
w=$base/warehouse
i=$base/reference
cp "$c"/new/native_helpers.py "$c"/new/effect_actor.py "$c"/interval/scope_source.py "$c"/interval/scope_writer.py "$scratch"/engine/
cp "$i"/cave/replay.py "$i"/cave/owner.py "$i"/cave/policy.py "$scratch"/engine/
cp "$i"/warehouse/station.py "$i"/warehouse/provider.py "$i"/cave/owner.py "$i"/cave/policy.py "$scratch"/station/
sh "$c"/interval/build_cave.sh "$c"/cave "$scratch"/cave
cp -a "$w"/transport "$scratch"/radio
sh "$scratch"/radio/build.sh
for layout in slack changed-geometry; do
 card=public-known; [ "$layout" = slack ] || card=public-changed
 for triple in fixed:0:0 move:0:0 move:1:0 move:1:1 split:0:0 split:1:0 third:0:0 third:1:0; do
  mode=${triple%%:*}; rest=${triple#*:}; transfer=${rest%%:*}; loss=${rest#*:}
  printf '%s %s %s %s %s\n' "$layout" "$card" "$mode" "$transfer" "$loss"
 done
done | xargs -n5 -P "${JOBS:-4}" sh -c '
 set -eu
 here=$1; scratch=$2; cave=$3; layout=$4; card=$5; mode=$6; transfer=$7; loss=$8
 python3 -B "$here/adapters/cave.py" "$scratch/engine" "$scratch/cave" "$cave/$card.json" "$cave/$layout.json" "$mode" "$transfer" "$loss" > "$scratch/cases/$layout-$mode-$transfer-$loss.json"
' _ "$here" "$scratch" "$c/cave"
(
 cd "$w"/mrws
 PYTHONPATH=simu python3 -B "$here"/adapters/warehouse.py "$scratch"/station "$w"/mrws "$scratch"/radio "$w"/station-prefix "$w"/gap
) > "$scratch"/station.jsonl
python3 -B "$here"/check_native.py "$scratch"/cases "$scratch"/station.jsonl "$i"/cave/EXPECTED.jsonl "$i"/warehouse/EXPECTED.jsonl
