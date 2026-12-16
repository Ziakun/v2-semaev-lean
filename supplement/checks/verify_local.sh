#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for name in cyclic length dyadic8 r8mult; do
    python3 -E -B "check/$name.py" >"$work/$name.log"
    cmp "check/$name.log" "$work/$name.log"
    echo "$name OK"
done
