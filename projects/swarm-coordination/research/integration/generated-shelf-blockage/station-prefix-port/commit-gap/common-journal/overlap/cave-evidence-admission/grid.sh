#!/bin/sh
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for layout in slack changed-geometry; do
 card=public-known; [ "$layout" = slack ] || card=public-changed
 for kind in local split forced headroom carried forced-carried split-carried; do
  python3 -B "$1/folded.py" "$2" "$3/$card.json" "$3/$layout.json" "$kind" 0 > "$4/$layout-$kind-0.json" &
  a=$!
  python3 -B "$1/folded.py" "$2" "$3/$card.json" "$3/$layout.json" "$kind" 1 > "$4/$layout-$kind-1.json" &
  b=$!
  wait "$a"; wait "$b"
 done
done
