#!/bin/sh
set -eu
auth=$(realpath "$1")
cd "$(dirname "$0")"
sh build.sh
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
XDG_CACHE_HOME="$scratch" MPLBACKEND=Agg MPLCONFIGDIR="$scratch" \
  sh -ec 'python3 -B audit.py "$1"; python3 -B interval_verify.py' sh "$auth" > "$scratch/results"
cmp EXPECTED.txt "$scratch/results"
cat "$scratch/results"
