#!/bin/sh
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for layout in slack changed-geometry; do
 card=public-known; [ "$layout" = slack ] || card=public-changed
 for mode in split no-fence custody-release deferred inband loss-ack lost-return; do
  printf '%s %s %s\n' "$layout" "$card" "$mode"
 done
done | xargs -n3 -P4 sh -c '
  set -eu
  base=$1; native=$2; input=$3; out=$4; layout=$5; card=$6; mode=$7
  python3 -B "$base/replay.py" "$native" "$input/$card.json" "$input/$layout.json" "$mode" > "$out/$layout-$mode.json"
' _ "$1" "$2" "$3" "$4"
