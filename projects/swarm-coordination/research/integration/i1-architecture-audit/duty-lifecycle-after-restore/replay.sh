#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c result/INPUTS.sha256 >&2
python3 -B result/replay.py
