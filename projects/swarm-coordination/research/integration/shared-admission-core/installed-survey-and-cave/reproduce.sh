#!/bin/sh
set -eu
joined=$(cd "${1:?pass staged joined sources}" && pwd)
cave=$(cd "${2:?pass staged cave assessor sources}" && pwd)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "$here"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
sh ../swarm-reactive-scope/build.sh "$joined"
sh "$here/build_cave.sh" "$cave" "$scratch/cave-built"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for k in tight slack nominal-event changed-geometry; do
    card=public-known
    if [ "$k" = changed-geometry ]; then card=public-changed; fi
    python3 -B cave_profile.py "$scratch/cave-built" "$cave/$card.json" "$cave/$k.json" > "$scratch/$k.json"
done
python3 -B survey_profile.py ../swarm-reactive-scope/runtime > "$scratch/survey.jsonl"
python3 -B authority_controls.py ../swarm-reactive-scope/runtime > "$scratch/controls.json"
python3 -B verify.py "$cave" "$scratch"
