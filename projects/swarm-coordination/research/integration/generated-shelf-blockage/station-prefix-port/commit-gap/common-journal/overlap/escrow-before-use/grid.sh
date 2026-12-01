#!/bin/sh
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for layout in slack changed-geometry; do
 card=public-known; [ "$layout" = slack ] || card=public-changed
 for c in fixed:0:0 move:0:0 move:1:0 move:1:1           budget:0:0 budget:1:0 split:0:0 split:1:0           third:0:0 third:1:0 both:0:0 force:0:0 force:1:0; do
    kind=${c%%:*}; rest=${c#*:}; transfer=${rest%%:*}; loss=${rest#*:}
    printf '%s\t%s\t%s\t%s\t%s\n' "$layout" "$card" "$kind" "$transfer" "$loss"
 done
done | xargs -n5 -P4 sh -c '
  set -eu
  base=$1; native=$2; input=$3; out=$4; layout=$5; card=$6; mode=$7; tx=$8; loss=$9
  python3 -B "$base/replay.py" "$native" "$input/$card.json" "$input/$layout.json" "$mode" "$tx" "$loss" > "$out/$layout-$mode-$tx-$loss.json"
' _ "$1" "$2" "$3" "$4"
