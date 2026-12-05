# Pair-covering exact values: reproducibility archive (revision v3, 5 December 2026)

Author: Morgan Brown, with computational assistance from Grok (xAI). Draft, not peer reviewed, not submitted or posted.
Thirteen candidate exact values C(v,k,2) obtained by generalizing Thomas Ball's degree-counting proof of C(41,9,2)=27.
Licenses: see `LICENSE` (MIT for code; CC BY 4.0 for text and data).

## One command
    ./verify_all.sh            # quick mode (default), ~35 s measured on a fresh extract
    ./verify_all.sh --full     # adds all thirteen solver-free checks and the solver runs, ~20-40 min
Requires Python 3 and bash. The solver steps need `pip install ortools scipy numpy` and are skipped with a message otherwise.

Measured on this archive while the build machine was heavily loaded (so these are upper estimates): `sha256sum -c` <1 s;
`verify_witnesses.sh` a few seconds; `tool/test_accounting_lemma.py` ~1 s; `tool/standalone_check.py` for (36,10,17) ~2 s,
(46,13,16) ~4 s, (52,14,18) ~13 s, (62,17,17) ~40 s, (66,18,17) ~60 s, (69,19,17) ~80 s (the larger cases take several minutes
each; `run_all_checks.sh` for all thirteen is ~14 min on an idle core); `tool/local_ip.py 58 16 17` ~11 s.
`tool/sanity2.py` (527 soundness entries) takes many hours and is not part of `verify_all.sh`.

## Contents
- `preprint/` main.tex, refs.bib, main.pdf (16 pages), response.md/pdf (round 1), response2.md/pdf (round 2, 3 pages). Build: `tectonic -X compile main.tex` or any LaTeX with bibtex.
- `c<v>_<k>_2/` per case: `PROOF.md`, standalone `check_lower_bound.py` (+log), witness design(s). `c81_21_2` has only a witness (not one of the thirteen).
- `supplementary/` three candidate values (not among the thirteen): LJCR 1.2.1 designs for (48,13)=19, (58,16)=18, (76,21)=18 and their verification log.
- `tool/` implementations: `local_ip.py` (CP-SAT, per-point model), `indep_check.py` (HiGHS MILP, pooled model), `standalone_check.py` (pure-Python DP, pooled model), `perpoint_milp.py`, `case_perpoint_milp.py` (per-point model in HiGHS), `relax_ablation.py`, `compare_local.py`, `verify_cover.py`, `verify_on_design.py`, `test_accounting_lemma.py`, `paper_check.py`, `sanity2.py`/`sanity2_part.py`, `sa/cover_sa.c` (annealing; `gcc -O3 -o cover_sa cover_sa.c -lm`), logs.
- `designs_real/` LJCR 1.2.1 design extracts; `live/live_t2.json` bounds snapshot used by `sanity2.py`.
- `SUMMARY.md`, `NOVELTY.md`, `LITERATURE.md`, `SHA256SUMS` (every file except itself).

## Status notes
- `tool/sanity2_combined.log`: 340 of 527 soundness entries completed, 0 false exclusions (run still in progress when this archive was cut).
- `lean/CoveringC73/` is a separate Lean 4 project, added beside this archive, proving `coveringNumber 73 17 2 = 23` with axioms `propext`, `Classical.choice`, and `Quot.sound` (no `native_decide`). It is not part of `SHA256SUMS`. Build, with elan: `cd lean/CoveringC73 && lake exe cache get && lake build && lake env lean Axioms.lean`. GitHub Actions runs the `cache get` and `lake build` steps. `lean/PairCover/` is the earlier partial formalization; CoveringC73 supersedes it for this one value. Nothing in the paper depends on either Lean project.
- Not included: copyrighted PDFs (Todorov 1989, Bryant et al. 2011, other papers), the 100 MB LJCR `covers.json`, virtual environments, caches.
- The three supplementary lower bounds rest on the per-point model (CP-SAT and HiGHS); no third solver-free implementation exists.
