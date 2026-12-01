#!/bin/sh
set -eu
joined=$(cd "${1:?staged joined source}" && pwd)
cave=$(cd "${2:?staged cave assessment source}" && pwd)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "$here"
while IFS="$(printf "\t")" read -r name sha; do
    test "$(git hash-object "$name")" = "$sha"
done < SHARED.tsv
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
sh ../swarm-reactive-scope/build.sh "$joined"
sh "$here/build_cave.sh" "$cave" "$work/cave-built"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B survey.py ../swarm-reactive-scope/runtime > "$work/survey.jsonl" &
survey=$!
for scenario in slack changed-geometry; do
    card=public-known
    if [ "$scenario" = changed-geometry ]; then card=public-changed; fi
    jobs=
    for mode in compatible blanket adverse latent; do
        python3 -B cave_windows.py "$work/cave-built" "$cave/$card.json" "$cave/$scenario.json" "$mode" > "$work/$scenario-$mode.json" &
        jobs="$jobs $!"
    done
    for job in $jobs; do wait "$job"; done
done
wait "$survey"
python3 -B verify.py "$work"
