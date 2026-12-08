#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
sha256sum -c SHA256SUMS
cd proofs/orders4-5
lean --version | grep -F '97c12b4b3a30da846df0acb6ea9bedffa21428ea'
python3 ../../audit/acquire.py
python3 ../../audit/check_pins.py
if [[ "${SKIP_CACHE:-0}" != 1 ]]; then
 mapfile -t modules < <(grep -h '^import Mathlib' ./*.lean | cut -d' ' -f2 | sort -u)
 lake exe cache get "${modules[@]}"
fi
lake --log-level=error build
lake env lean ../../audit/Contracts.lean | diff -u ../../audit/axioms.txt -
lake env lean ../../audit/Dependencies.lean | LC_ALL=C sort -u | diff -u ../../audit/dependencies.tsv -
while IFS= read -r m; do
 lake env leanchecker "$m"
 echo "Kernel replay passed: $m"
done <modules.txt
bash ../../audit/verify-reconstruction.sh
