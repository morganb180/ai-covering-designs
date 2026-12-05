#!/usr/bin/env bash
# Run every case folder's pure-Python check_lower_bound.py, then verify_witnesses.sh.
# No third-party packages. Exits nonzero if any check fails.
set -u
cd "$(dirname "$0")"
export PYTHONUNBUFFERED=1
shopt -s nullglob
scripts=(c*/check_lower_bound.py)
if ((${#scripts[@]} == 0)); then
  echo "No check_lower_bound.py scripts found" >&2
  exit 1
fi
fail=0
for script in "${scripts[@]}"; do
  echo "=== ${script} ==="
  if python3 "$script"; then
    echo "PASS ${script}"
  else
    echo "FAIL ${script}" >&2
    fail=1
  fi
done
echo "=== verify_witnesses.sh ==="
if bash verify_witnesses.sh; then
  echo "PASS verify_witnesses.sh"
else
  echo "FAIL verify_witnesses.sh" >&2
  fail=1
fi
if ((fail != 0)); then
  echo "One or more checks failed (${#scripts[@]} lower-bound scripts, plus witness verification)" >&2
  exit 1
fi
echo "All ${#scripts[@]} lower-bound checks passed"
echo "All witness designs passed"
exit 0
