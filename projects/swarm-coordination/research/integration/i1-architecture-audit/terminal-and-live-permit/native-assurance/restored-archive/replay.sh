#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
[ "$#" -eq 4 ]
tab=$(printf '\t')
verify(){
  dir=$1
  manifest=$2
  while IFS="$tab" read -r file repository revision path expected; do
    [ "$(git hash-object "$dir/$file")" = "$expected" ]
  done < "$here/$manifest"
}
verify "$1" ACTUATOR_INPUTS.tsv
verify "$2" ADMIN_INPUTS.tsv
verify "$3" FENCE_INPUTS.tsv
verify "$4" LIFETIME_INPUTS.tsv
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python -B "$here/coverage.py" > "$out"
diff -u "$here/EXPECTED_MODEL.txt" "$out"
python -B "$here/restored.py" "$1" "$2" "$3" "$4" > "$out"
diff -u "$here/EXPECTED.txt" "$out"
printf '%s\n' "Restored archive and matched direct outcomes reproduced"
