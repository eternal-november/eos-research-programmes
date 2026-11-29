#!/bin/sh
set -eu
cd "$(dirname "$0")"
while read -r expected file; do
    test "$(git hash-object "$file")" = "$expected"
done < PINS.tsv
export PYTHONDONTWRITEBYTECODE=1
python3 -u verify.py
