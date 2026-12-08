# Pair-covering exact values: reproducibility archive (revision v6, 6 December 2026)

Author: Philip Morgan Brown, with computational assistance from Grok (xAI). Release candidate for external mathematical review. Not peer reviewed; not submitted to a journal and not posted to a preprint server.
FOURTEEN exact values C(v,k,2) obtained by generalizing Thomas Ball's degree-counting proof of C(41,9,2)=27 with integer (Lagrangian) certificates that are verified exactly in Lean 4. Title of the paper: "Exact Pair-Covering Numbers via Degree Counting and Formally Verified Integer Certificates". Ten of the lower bounds are, to our knowledge, new. The lower bounds for (46,13), (62,17), (66,18) and (73,17) already follow from Hall, Horsley and Stinson, Des. Codes Cryptogr. 92 (2024) 2863-2879, Theorem 1.5 and Lemma 3.4; the exact values were not found previously recorded, and the proofs here are independent of that paper. The per-point model and the pooled certificate engine are incomparable (10 cells settled only by the pooled engine and 6 only by the per-point model, on a frozen set of 298 cells). The research scope is frozen at these fourteen values.
Licenses: see `LICENSE` (MIT for code; CC BY 4.0 for text and our own data; third-party designs are credited there and in the paper).

## One command
    ./verify_all.sh            # quick mode (default): a few minutes (see runtimes)
    ./verify_all.sh --full     # adds all fourteen solver-free case checks and the solver runs (~40 min on a loaded 8-core box)
Requires Python 3 and bash. The solver steps need `pip install ortools scipy numpy` and are skipped with a message otherwise.
`verify_all.sh --quick` also re-checks all 162 pooled Lean certificates in exact Python (step 5c). The seven additional per-point certificates for (48,13) are checked in Lean only. Lean is NOT rebuilt by `verify_all.sh` (needs elan and a mathlib cache; see `lean/CoveringC73/README.md`); the Lean logs in the snapshot are the record of the build on the authors box.

Step 5b of `verify_all.sh` re-proves, from scratch and without reading any saved log, that the two (48,13) cells (A,e)=(3,11),(3,12)
are infeasible in the per-point model (`tool/perpoint_dp.py`); `tool/promoted_check.py` stops with an error unless both are proved,
and only then runs the pooled DP with those cells excluded. It is part of `--quick` (about 54 CPU s for the cells + 25 s for the DP).

## Expected runtimes (measured on a heavily loaded box, so upper estimates)
`sha256sum -c` <1 s; `verify_witnesses.sh` a few seconds; `tool/test_accounting_lemma.py` ~1 s; `tool/standalone_check.py` for
(36,10,17) ~2 s, (46,13,16) ~4 s, (52,14,18) ~13 s, (62,17,17) ~40 s, (66,18,17) ~60 s, (69,19,17) ~80 s; `c48_13_2/check_lower_bound.py`
~80 CPU s; `tool/local_ip.py 58 16 17` ~11 s. `run_all_checks.sh` (all fourteen) ~15 min on an idle core. `verify_all.sh --full` passed in 17 min 58 s wall (18 min 46 s user) on a fresh extract of v5; an earlier v3 run of thirteen cases took 2206 s under load.
`tool/sanity2.py` (527 soundness entries) takes many hours and is not part of `verify_all.sh`; it finished: 527 of 527, 0 false exclusions (`tool/sanity2_combined.log`).
`tool/check_certificates.py` (162 pooled integer certificates, exact Python) ~1 s. Lean (not part of `verify_all.sh`): `lake build` 3 min 37 s wall (18413 jobs) from a fresh extract of the v5 archive with the mathlib cache already fetched (`lake exe cache get`); an earlier build on a heavily loaded box took 6 min 33 s; per-module `leanchecker` replay: 27 modules, 5.5-29 s each, 2.9-4.9 GB peak RAM per module (`lean/CoveringC73/logs/leanchecker_per_module.log`). The aggregate replay of `CoveringC73.Cases` in one process runs out of memory on a 15 GB machine (disclosed limitation).

## Contents
- `preprint/` contains the PDF, LaTeX source and bibliography. Run `tectonic -X compile main.tex` in that directory.
- `c<v>_<k>_2/` per case: `PROOF.md`, standalone `check_lower_bound.py`, witness design(s). `c48_13_2` is the fourteenth case (per-point model; its check runs `../tool/promoted_check.py`). `c81_21_2` has only a witness (not one of the fourteen).
- `supplementary/` two further cases, not among the fourteen and not claimed, stated only as a conjecture (paper Section 6.3, Conjecture 13): LJCR 1.2.1 designs giving the upper bounds C(58,16,2)<=18 and C(76,21,2)<=18, and their verification log. Status of their solver-free cell checks: `tool/perpoint_dp_further_cases_status.txt`.
- `tool/` implementations: `local_ip.py` (CP-SAT, per-point model), `indep_check.py` (HiGHS MILP, pooled), `standalone_check.py` (pure-Python pooled DP), `perpoint_milp.py`, `case_perpoint_milp.py` (per-point model in HiGHS), `perpoint_dp.py` (solver-free per-point cell decision), `promoted_check.py`, `diff_cells.py`, `relax_ablation.py`, `compare_local.py`, `verify_cover.py`, `verify_on_design.py`, `test_accounting_lemma.py`, `paper_check.py`, `sanity2.py`/`sanity2_part.py`, `sa/cover_sa.c`, logs.
- `designs_real/` LJCR 1.2.1 design extracts; `live/live_t2.json` bounds snapshot used by `sanity2.py`.
- `lean/CoveringC73/` the complete Lean 4 + mathlib project (v2, 72 files): all FOURTEEN values machine-checked end to end (`coveringNumber v k 2 = U` and `IsLeast`), general degree-counting framework in `CoveringC73/General/`, one generated file per case in `CoveringC73/Cases/`, integer Lagrangian certificates (no dynamic program), per-point (F4) certificates for (48,13), `Sanity.lean` negative tests, `Axioms.lean`, lakefile.toml, lean-toolchain v4.37.0-rc2, lake-manifest.json (mathlib 0c200c9b), README, MANUSCRIPT_NOTES.md, logs, certs, ci, tools, witnesses. Built on the authors box (logs/build.log). The v5 CI workflow passed on GitHub Actions on PR #2 at head 06c5167 (https://github.com/morganb180/ai-covering-designs/pull/2); the v6 files have not yet been run on GitHub. Checkers assume 1<=E<v (true in all 14 cases; E=0 means every point has minimum degree, and is a perfect covering only if also s0=0). Excluded: `.lake`, `.git`, `__pycache__`.
- `SUMMARY.md`, `NOVELTY.md`, `LITERATURE.md`, `SHA256SUMS` (every file except itself).

## Status notes
- `tool/sanity2_combined.log`: 527 of 527, 0 false exclusions.
- (58,16) and (76,21) are conjectures (paper Section 6.3, Conjecture 13), not established equalities: the per-point solver-free check proved only the (58,16) cell (6,12); the other four cells were stopped without result when the scope was frozen. The upper bounds 18 are verified designs; the matching lower bounds are a two-solver statement only and are not formalized.
- Not included: copyrighted PDFs (Todorov 1989, Bryant et al. 2011, other papers), the 100 MB LJCR `covers.json`, virtual environments, caches.
- Pull request #2 (v5) was merged into `main` (commit 7e4ae52). This v6 archive, including the 6 December 2026 novelty correction, is on the open pull request #3 and is not merged. Nothing has been posted to a preprint server or submitted to a journal.

Paper 3 gives the sharp threshold L(22)=9/38. Since 17/73 < 9/38, it supplies an alternative exclusion of a 22-block covering in the (73,17,2) row. See the revised introduction.
