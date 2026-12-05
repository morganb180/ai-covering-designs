# Pair-covering exact values: reproducibility archive (revision v2, 5 December 2026)

Draft (v2, updated after reading Todorov 1989 and Bryant et al. 2011), not peer reviewed, not submitted or posted. Thirteen candidate exact values C(v,k,2) obtained by
generalizing Thomas Ball's degree-counting argument for C(41,9,2)=27. To our knowledge, no prior proof of any of these thirteen values exists. See `preprint/main.pdf`
(paper, 11 pages), `preprint/response.md` / `response.pdf` (point-by-point reply to the referee),
`SUMMARY.md`, `NOVELTY.md`.

## Contents
- `preprint/` main.tex, refs.bib, main.pdf, response.md, response.pdf
- `c<v>_<k>_2/` per case: `PROOF.md`, standalone `check_lower_bound.py` (+ log), witness design(s)
  (`c81_21_2` has only a witness; it is not one of the thirteen)
- `tool/` implementations and tests:
  `local_ip.py` (CP-SAT), `indep_check.py` (scipy/HiGHS MILP), `standalone_check.py` (pure-Python DP),
  `verify_cover.py` (pair-coverage checker), `verify_on_design.py`, `test_accounting_lemma.py`,
  `sa/cover_sa.c` (simulated annealing), logs (`sanity2.log` = soundness test, partial run)
- `designs_real/` LJCR 1.2.1 designs extracted from Zenodo covers.json (the 100 MB extract itself is not included)
- `lean/PairCover/` Lean 4 project (partial formalization; `axioms.log`)
- `SHA256SUMS`

## Run commands (from this directory)
    bash run_all_checks.sh          # pure Python, no packages: all thirteen lower-bound checks, then verify_witnesses.sh
    bash verify_witnesses.sh        # all upper-bound designs: every pair covered
    python3 tool/standalone_check.py 73 17 22     # one case: v k b  -> "IMPOSSIBLE => C(73,17,2) >= 23"
    python3 tool/test_accounting_lemma.py         # randomized test of the accounting lemma
    python3 tool/paper_check.py                   # theorem-by-theorem check of Todorov 1989 and Bryant et al. 2011 on all cases
    # optional (need: pip install ortools scipy numpy)
    python3 tool/local_ip.py 73 17 22             # CP-SAT model
    python3 tool/indep_check.py 73 17 22          # HiGHS MILP model
    # simulated annealing witness for (62,17,2) (reproduces c62_17_2/witness18_sa_seed2.txt, ~5-15 min):
    gcc -O3 -march=native -o tool/sa/cover_sa tool/sa/cover_sa.c -lm
    tool/sa/cover_sa 62 17 18 2 6000000000 0.8 > out.txt && cmp out.txt c62_17_2/witness18_sa_seed2.txt
    # Lean (needs elan; downloads mathlib cache):
    cd lean/PairCover && lake exe cache get && lake build && lake env lean Axioms.lean
    # paper: tectonic -X compile preprint/main.tex   (or any LaTeX with bibtex)

## Provenance of the upper-bound designs
See Table 2 of the paper. Five were added in v2: (67,18), (70,15), (73,13) from LJCR 1.2.1
(Zenodo 10.5281/zenodo.24119701); (65,14) from github.com/arhancanli/quantavane-covering-records
commit ad8554a; (62,17) generated here (seed above; rerun reproduced it byte-for-byte).

## Not included / not done
The copyrighted PDFs of Todorov (1989) and Bryant et al. (2011) are NOT included (obtain them from Springer to follow `NOVELTY.md`, which quotes the theorems used). Todorov's earlier papers and the Mills survey are unread. Lean formalization is partial;
the sanity run (`tool/sanity2.py`) covers only part of its 527 entries in the log.
