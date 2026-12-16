#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
test "$(python3 -c 'import sys; print(sys.flags.optimize)')" = 0
for m in r7nine r7threshold r7edge r7deformation r7mean; do
  python3 -B "check/${m}_check.py" audit >"$work/check.txt"
  cmp "$work/check.txt" "check/${m}_check.log"
  echo "$m OK"
done
(cd audit;python3 -B extra.py >"$work/extra.log")
tail -1 "$work/extra.log" |grep -w OK
g++ -std=c++17 -O3 -Wall -Werror -fsanitize=undefined -fno-sanitize-recover=all check/counterexample.cpp -o "$work/counterexample"
"$work/counterexample" >"$work/counterexample.log"
cmp check/counterexample.log "$work/counterexample.log"
echo "counterexample OK"
python3 -B -E check/grid.py >"$work/grid.log"
cmp check/grid.log "$work/grid.log"
echo "grid OK"
echo 'R7 supplementary tests passed.'

