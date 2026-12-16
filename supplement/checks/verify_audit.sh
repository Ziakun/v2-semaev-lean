#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
v=$(mktemp -d)
trap 'rm -rf "$v"' EXIT
cp -R audit "$v/"
cd "$v/audit"
export PYTHONDONTWRITEBYTECODE=1
test "$(python3 -c 'import sys;print(sys.flags.optimize)')" = 0
check_output() {
  cmp "$root/audit/$1" "$1"
  echo "$1 byte-for-byte OK"
}
# Regenerate in a fresh copy, never using a saved result as the output.
for name in lifts boundary sharp branch_mass mean global_mean; do
  rm -f "$name.csv"
  python3 -E -B "$name.py" >"$name.log"
  check_output "$name.csv"
  check_output "$name.log"
done
g++ -O3 -std=c++17 -Wall -Werror -fsanitize=undefined -fno-sanitize-recover=all ternary.cpp -o "$v/ternary"
"$v/ternary" > ternary.csv
check_output ternary.csv
g++ -O3 -std=c++17 -Wall -Werror -fsanitize=undefined -fno-sanitize-recover=all quartic_means.cpp -o "$v/quartic"
awk -F, 'NR>1&&$1<=5 {print $1,($1==3?4:3),$3,$4,$5}' finite/permutations.csv >quartic_means.in
check_output quartic_means.in
"$v/quartic" <quartic_means.in >quartic_means.dat
check_output quartic_means.dat
python3 -E -B quartic_means.py >quartic_means.log
check_output quartic_means.log
check_output quartic_means.csv
(cd example && python3 -E -B certificate.py >certificate.log)
check_output example/certificate.log
(cd marks && rm -f orbits.csv && python3 -E -B marks.py >marks.log)
check_output marks/marks.log
check_output marks/orbits.csv
bash finite/verify.sh
