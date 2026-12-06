#!/usr/bin/env bash
# One-command verification.  Usage:  ./verify_all.sh [--quick|--full]   (default: --quick)
#   --quick : checksums, all 18 witness designs (the (48,13) design included), accounting-lemma test, theorem-by-theorem check of the two prior papers,
#             three solver-free lower-bound checks, the solver-free proof of the two (48,13) per-point cells followed by the promoted
#             check for C(48,13,2)>=19 (about 80 CPU seconds), the exact re-check of the 162 integer certificates (1 second), and (if ortools/scipy/numpy are installed) the per-point
#             CP-SAT model on one disagreement case.  About 2-4 minutes.
#   --full  : everything in --quick, plus all fourteen solver-free lower-bound checks (about 15 min), the CP-SAT, MILP and
#             per-point-HiGHS runs on the fourteen cases and the two further (unclaimed) cases (needs ortools, scipy, numpy;
#             skipped with a message otherwise; about 20-40 min).
# The long soundness run (tool/sanity2.py, 527 entries, many hours) is NOT run here; its logs are in tool/sanity2_combined.log.
set -u
MODE=${1:---quick}
cd "$(dirname "$0")"
export PYTHONUNBUFFERED=1
fail=0
step(){ echo; echo "=== $* ==="; }
run(){ if "$@"; then echo "PASS: $*"; else echo "FAIL: $*" >&2; fail=1; fi; }
have(){ python3 -c "import $1" 2>/dev/null; }

step "1. checksums"; run sha256sum -c --quiet SHA256SUMS
step "2. upper-bound witnesses (all pairs covered)"; run bash verify_witnesses.sh
step "3. accounting lemma randomized test"; run python3 tool/test_accounting_lemma.py
step "4. Todorov 1989 / Bryant et al. 2011 theorem-by-theorem check"; run python3 tool/paper_check.py
step "5. solver-free lower-bound checks (selected)"
for a in "36 10 17" "46 13 16" "52 14 18"; do
  out=$(python3 tool/standalone_check.py $a | tail -n 1); echo "$a: $out"
  case "$out" in *IMPOSSIBLE*) ;; *) echo "FAIL: standalone_check $a" >&2; fail=1;; esac
done
step "5b. (48,13;b=18): re-prove the two per-point cells infeasible (perpoint_dp.py, solver-free, no saved logs), THEN run the DP with them excluded"
out=$(cd tool && python3 promoted_check.py 48 13 18 3:11 3:12 2>&1); rc=$?; echo "$out" | grep -E "perpoint_dp|SOLVER-FREE|FAIL"
ncell=$(echo "$out" | grep -c "INFEASIBLE (proved)")
if [ $rc -ne 0 ] || [ "$ncell" -ne 2 ] || ! echo "$out" | grep -q "C(48,13,2) >= 19"; then
  echo "FAIL: (48,13) cells not both proved infeasible, or promoted DP did not rule out b=18 (rc=$rc, proved cells=$ncell)" >&2; fail=1
else echo "PASS: both (48,13) cells proved infeasible, then C(48,13,2) >= 19"; fi
step "5c. exact integer re-check of all 162 Lagrangian certificates used by the Lean formalization (pure Python, no solver)"
out=$(python3 tool/check_certificates.py 2>&1); rc=$?; echo "$out" | tail -n 3
if [ $rc -ne 0 ] || ! echo "$out" | grep -q "ALL CERTIFICATES VERIFIED (162 certificates in 14 cases)"; then
  echo "FAIL: certificate re-check (rc=$rc)" >&2; fail=1; else echo "PASS: certificates"; fi
if have ortools && have scipy && have numpy; then
  step "6. per-point CP-SAT model on a disagreement case (expects RULED_OUT)"
  out=$(cd tool && python3 local_ip.py 58 16 17 | tail -n 1); echo "$out"
  case "$out" in *RULED_OUT*) ;; *) echo "FAIL: local_ip 58 16 17" >&2; fail=1;; esac
else
  echo; echo "SKIP 6: ortools/scipy/numpy not installed (pip install ortools scipy numpy)"
fi
if [ "$MODE" = "--full" ]; then
  step "7. all fourteen solver-free checks"; run bash run_all_checks.sh
  if have ortools && have scipy && have numpy; then
    step "8. HiGHS-MILP block-type model (all gap-1 cases in tool/keep_step1.json) and per-point HiGHS on (48,13) and the two further cases (58,16), (76,21)"
    run bash -c 'cd tool && bash run_indep.sh | tail -n 40'
    for a in "58 16 17" "48 13 18" "76 21 17"; do
      out=$(cd tool && python3 case_perpoint_milp.py $a | tail -n 1); echo "per-point HiGHS $a: $out"
      case "$out" in *RULED_OUT*) ;; *) echo "FAIL: per-point HiGHS $a" >&2; fail=1;; esac
    done
  fi
fi
echo
if [ $fail -eq 0 ]; then echo "verify_all ($MODE): ALL CHECKS PASSED"; else echo "verify_all ($MODE): SOME CHECKS FAILED" >&2; exit 1; fi
