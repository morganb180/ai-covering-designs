#!/usr/bin/env bash
# Run every case folder's pure-Python check_lower_bound.py.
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
if ((fail != 0)); then
  echo "One or more checks failed (${#scripts[@]} scripts run)" >&2
  exit 1
fi
echo "All ${#scripts[@]} checks passed"
exit 0
