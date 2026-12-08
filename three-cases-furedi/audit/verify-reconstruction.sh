#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../proofs/orders4-5"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for m in ReconstructionFinish ReconstructionTheorem; do
  lake env lean --root=../../audit/reconstruction -o "$out/$m.olean" "../../audit/reconstruction/$m.lean"
  lake env leanchecker "$m"
  echo "separate replay passed $m"
done
