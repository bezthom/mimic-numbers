#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version
lean -DwarningAsError=true Main.lean > "$tmp/axioms"
cat "$tmp/axioms"
test "$(grep -c 'depends on axioms' "$tmp/axioms")" -eq 10
if grep -Ev "^'Mimic\.[[:alpha:]]+' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$" "$tmp/axioms"; then
    echo "Unexpected dependency or output" >&2
    exit 1
fi
python3 check.py > "$tmp/python.csv"
"${CXX:-c++}" -std=c++17 -Wall -Wextra -O2 audit.cpp -o "$tmp/audit"
"$tmp/audit" > "$tmp/cpp.csv"
cmp "$tmp/python.csv" counts.csv
cmp "$tmp/cpp.csv" counts.csv
echo 'Both programs reproduced counts.csv'
