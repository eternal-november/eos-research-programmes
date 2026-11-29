#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
for m in ACTUATOR ADMIN FENCE; do
 case "$m" in ACTUATOR) P="$1";; ADMIN) P="$2";; FENCE) P="$3";; esac
 while IFS="$(printf '\t')" read -r f repo rev name blob; do
  test "$(git hash-object "$P/$f")" = "$blob"
 done < "$H/${m}_INPUTS.tsv"
done
python3 -B "$H/lifetime.py" "$1" "$2" "$3"
