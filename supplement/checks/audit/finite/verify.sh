#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp finite.cpp small.py crosscheck.py extensions.py "$out/"
(
  cd "$out"
  g++ -O3 -std=c++17 -Wall -Wextra -Werror finite.cpp -o finite
  ./finite 1009 251 >finite.log
  python3 -E -B small.py >small.log
  python3 -E -B crosscheck.py >crosscheck.log
  python3 -E -B extensions.py >extensions.log
)
for file in counts.csv pairs.csv permutations.csv finite.log nine.csv small.log formula.csv threes.csv crosscheck.log extensions.csv extension_permutations.csv extensions.log; do
  cmp "$file" "$out/$file"
  echo "$file OK"
done
echo "All 12 files reproduced byte for byte. Finite checks only."
