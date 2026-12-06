# CoveringC73 v2: machine-checked exact pair-covering numbers (Lean 4 + mathlib)

Version v2, 5 Dec 2026. Built for independent review. **Not published, pushed or submitted anywhere.**

This project proves 14 exact values `C(v,k,2)`, each in two forms:
`coveringNumber v k 2 = U` and `IsLeast {b | Covers v k 2 b} U`. They rest on a general, machine-checked
degree-counting framework and verified certificate checkers. There is no `sorry`, no `native_decide` and no custom axiom.
The v1 theorem `coveringNumber_73_17_2` (hand-formalized proof) is kept intact.

## Status of the 14 values

| value | Lean theorems | status | lower-bound certificate | upper-bound witness | module build |
|---|---|---|---|---|---|
| C(73,17,2) = 23 | `coveringNumber_73_17_2`, `isLeast_73_17_2` (v1, hand proof) and `…_gen` (checker) | machine-checked end to end | v1: tangent line; v2: 6 Lagrangian + interval F3 | Atzeni (= designs_real) | 13 s (+Upper 37 s) |
| C(36,10,2) = 18 | `coveringNumber_36_10_2_eq`, `isLeast_36_10_2` | machine-checked end to end | 7 Lagrangian + interval F3 | doubled construction | 14 s |
| C(46,13,2) = 17 | `…_46_13_2…` | machine-checked end to end | 8 Lagrangian + interval F3 | = designs_real | 17 s |
| C(52,14,2) = 19 | `…_52_14_2…` | machine-checked end to end | 12 Lagrangian + interval F3 | = designs_real | 21 s |
| C(56,15,2) = 19 | `…_56_15_2…` | machine-checked end to end | 13 Lagrangian + interval F3 | derived from C(57,15) design | 35 s |
| C(66,18,2) = 18 | `…_66_18_2…` | machine-checked end to end | 14 Lagrangian + interval F3 | doubled construction | 16 s |
| C(69,19,2) = 18 | `…_69_19_2…` | machine-checked end to end | 15 Lagrangian + interval F3 | Perona (= designs_real) | 26 s |
| C(80,22,2) = 18 | `…_80_22_2…` | machine-checked end to end | 16 Lagrangian + interval F3 | LJCR (= designs_real) | 35 s |
| C(67,18,2) = 19 | `…_67_18_2…` | machine-checked end to end | 15 Lagrangian + interval F3 | LJCR (= designs_real) | 27 s |
| C(70,15,2) = 28 | `…_70_15_2…` | machine-checked end to end | 12 Lagrangian + interval F3 | LJCR (= designs_real) | 30 s |
| C(73,13,2) = 39 | `…_73_13_2…` | machine-checked end to end | 10 Lagrangian + interval F3 | LJCR (= designs_real) | 35 s |
| C(62,17,2) = 18 | `…_62_17_2…` | machine-checked end to end | 13 Lagrangian + interval F3 | SA design (seed 2) | 23 s |
| C(65,14,2) = 28 | `…_65_14_2…` | machine-checked end to end | 11 Lagrangian + interval F3 | Canli repository | 26 s |
| C(48,13,2) = 19 | `coveringNumber_48_13_2_eq`, `isLeast_48_13_2` | machine-checked end to end | 10 Lagrangian + **7 per-point (F4) certificates with an integer split on N** + interval F3 | LJCR (= designs_real) | 8 s |

Module times are wall-clock in a parallel `lake build` on an uncontended 8-core box (an earlier run that built the same 13 case files). The final clean build in `logs/build.log` succeeded in 6m33s wall-clock (2m32s user CPU), but the box was heavily loaded by other jobs at the time (load average ~36), so its per-module times are inflated. In that build, C48_13 took 8.2 s, PerPoint 20 s and Checker4 7.4 s. No case needed a DP certificate.
Nothing resisted formalization. (48,13) needed a new local system (F4, `General/PerPoint.lean`), described in
`MANUSCRIPT_NOTES.md` §4.

## Definitions (unchanged from v1; indexed families throughout)


```lean
def IsCovering (v k t b : ℕ) (B : Fin b → Finset (Fin v)) : Prop :=
  (∀ i, (B i).card = k) ∧ ∀ T : Finset (Fin v), T.card = t → ∃ i, T ⊆ B i
def Covers (v k t b : ℕ) : Prop := ∃ B : Fin b → Finset (Fin v), IsCovering v k t b B
noncomputable def coveringNumber (v k t : ℕ) : ℕ := sInf {b | Covers v k t b}
```

* **Indexed-family convention:** blocks are a function `Fin b → Finset (Fin v)`, so repeated blocks are allowed.
  Every block has size **exactly** `k`. This is the "exactly k" choice; no "≤ k" variant is used.
* **Well-posedness:** `covers_exists : t ≤ k → k ≤ v → ∃ b, Covers v k t b` (all k-subsets as blocks), so
  `coveringNumber` is a genuine minimum (`coveringNumber_spec`, `coveringNumber_le`).
* **Padding:** `Covers.mono : Covers v k t b → 0 < b → b ≤ b' → Covers v k t b'` (repeat block 0).
  With `not_covers_zero` (0 blocks cannot cover a pair when v ≥ 2) this gives
  `lt_coveringNumber_of_not_covers : 2 ≤ k ∧ k ≤ v → ¬ Covers v k 2 b → b < coveringNumber v k 2`.
  So "C ≥ 23" follows from "no 22-block covering".
* `isCovering_two_iff`: for t = 2 the condition is "every pair of distinct points lies in a common block".


## Layout

| file | content |
|---|---|
| `CoveringC73/Defs.lean`, `Upper.lean`, `Lower.lean`, `Main.lean` | v1: definitions, Atzeni witness, hand-formalized lower bound, `coveringNumber_73_17_2` |
| `General/Counting.lean` | F1 and degree counting for any `(v,k,b,r0)` with `(k-1)(r0-1)+1 < v`: `deg_ge`, `sum_eps` (`Σ eps = bk − v r0`), `card_NL_le` (≤ E non-low points), `exists_low` (when `E < v`) |
| `General/Local.lean` | F2 for every block (`local_lemma`, subtraction-free), Lagrangian `Cert`, `cert_sound` |
| `General/Accounting.lean` | F3 accounting at a low point (`accounting`): `v ≤ q + H + 1`, `q + D + H = (k−1) r0`, `E + D ≤ Σ e_i ≤ E + D(E+1−H)` |
| `General/Checker.lean` | `caseOK` and `not_covers_of_caseOK : caseOK … = true → ¬ Covers v k 2 b`, including the F3 enumeration (`mnRow`/`mxRow`) and its completeness `dp_sound` |
| `General/PerPoint.lean` | F4: per-point sums by excess class (`local_lemma4`), `Cert4` with the `ν·[a≥1]` term, `cert4_sound` |
| `General/Checker4.lean` | `caseOK4` / `not_covers_of_caseOK4` (adds per-point certificates for every class split and every `N < b`) |
| `General/Witness.lean` | `pairCheck` (reflective pair-coverage check) and `pairCheck_sound` |
| `General/Final.lean` | `coveringNumber_eq_of`, `isLeast_of` (padding argument) |
| `Cases/C*.lean` | 14 generated case files: witness, `witness_card` and `witnessList_pairCheck` (both `decide +kernel`), certificate data, `checker_ok` (`decide +kernel`), and the two final theorems |
| `Sanity.lean` | negative tests: the checkers return `false` on false claims (`b = U`) and tampered data |
| `Axioms.lean` | `#check` and `#print axioms` for every final theorem and the main framework lemmas |
| `certs/` | untrusted generators: `gencert.py` (writes `certs.json`), `gencert4.py` (writes `certs4.json`), `lagr.py`, `f3.py`, LP checks `pp_lp.py`, `pp_lp2.py` |
| `tools/gen_cases.py` | regenerates `Cases/` from `certs/*.json` and `witnesses/` (CI checks it is in sync) |
| `witnesses/` | the 14 block lists (1-based) |
| `ci/pair-covering-exact-values.yml` | CI workflow for the repository (see below) |
| `MANUSCRIPT_NOTES.md`, `manuscript_snippet.tex` | notes and LaTeX for the manuscript (Section 6 rewrite); `preprint/main.tex` not touched |

## How the lower bounds are proved
Each case supplies untrusted data: an allowed-profile table `al` with entries `(A, lo, hi)`, a list of `Cert`s and,
for (48,13), a list of `Cert4`s. `checker_ok` evaluates the Boolean checker on this data with `decide +kernel`.
The checker's soundness theorem is proved once, from the definitions. The checker verifies:
1. the domain conditions `2 ≤ k ≤ v`, `(k−1)(r0−1)+1 < v` and `1 ≤ E < v`;
2. every certificate's box inequality (`β ≤ g` on the whole integer box);
3. coverage: every local profile `(A, e)` is either in `al` or refuted by a certificate with a positive margin.
   For `Cert4`, this must hold for every split of the non-low points into excess classes and for every `N < b`;
4. F3: for every `H` and `q`, the min/max of `Σ lo`/`Σ hi` over **all** `r0`-tuples of `al` entries contradicts the
   accounting bounds. The enumeration is computed inside the checker, and `dp_sound` proves it complete.

### v1 hand proof of C(73,17,2) ≥ 23 (`Lower.lean`, unchanged)

For `B : Fin 22 → Finset (Fin 73)` with all blocks of size 17 covering all pairs (these are the only hypotheses of
`Lower.no_family`):
1. `star` and `sum_lam_univ`: ∑_z λ(x,z) = 17·deg x (double counting). With λ(x,z) ≥ 1 for z ≠ x this gives
   `deg_ge`: deg x ≥ 5 (F1).
2. `sum_deg`: ∑_x deg x = 374 = 73·5 + 9, so `card_NL_le`: at most 9 non-low points (deg ≥ 6), and `exists_low`
   gives a low point.
3. `local_lemma` (F2): **every** block contains ≥ 4 non-low points. If a block had h ≤ 3 non-low and A = 17 − h ≥ 14
   low points, then with a_j, c_j the low and non-low points it shares with each of the other 21 blocks: (i) ∑a_j = 4A,
   (ii) ∑c_j ≥ 5h, c_j ≤ h, (iii) ∑a_j(a_j+c_j) ≤ 12A (each low point y of the block has ∑_{z∈block} λ(y,z) ≤ 85 − 56).
   The per-block inequality `key_ineq`, a² + ac ≥ 5a − 6 + c for c ≤ 6 (from (a−2)(a−3) ≥ 0), sums to
   20A + 5h ≤ 12A + 126, which is impossible for A + h = 17 and h ≤ 3.
4. `no_family` (F3): the 5 blocks through a low point x carry ≥ 20 non-low incidences by step 3, but
   ∑_{z non-low} λ(x,z) ≤ 85 − 5 − (72 − |NL|) ≤ 17.

**Differences from `c73_17_2/PROOF.md`, both deliberate and checked by Lean.** The case analysis by A ∈ {14,…,17}
and by m (balanced minimum, 224 > 204, etc.) is replaced by the single tangent-line bound above. Repeats are counted
as ∑_{z∈B0} λ(y,z) ≤ 29 rather than ∑(λ−1) ≤ 8, which is equivalent. The local lemma is stated for every block, not just
blocks through a low point: h ≤ 3 already forces ≥ 14 low points, so the hypothesis was redundant. The mathematics is the
same argument, and the corrected 224 figure is not needed.


## Axioms (`lake env lean Axioms.lean`, full log in `logs/axioms.log`)
Every `#print axioms` line (51 in total: 28 final theorems, the v1 lemmas and the framework lemmas) reads
`[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`, no `Lean.ofReduceBool` and no custom axiom.

**Source scan** (`logs/forbidden_grep.log`): `grep -rnwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|ofReduceBool"`
over all `.lean` sources. It matches only the two prose lines of the `Upper.lean` docstring.

**Independent kernel replay, per module** (`logs/leanchecker_per_module.log`, `tools/leanchecker_per_module.py`): `lake env leanchecker <module>`
is run in its own process for each of the 27 modules that declare theorems (4 original, 8 `General`, 14 `Cases`, `Sanity`); all 27 exit 0.
Resources, measured on the build box (8 cores, load average about 15, mathlib already built): 5.5-29 s wall-clock per module (257 s in total, sequential),
peak resident memory 2.9-3.6 GB per module and 4.9 GB for `CoveringC73.Upper` (the 23-block witness of (73,17)). A runner needs about 6 GB of RAM per replay.
**Limitation:** the aggregator module `CoveringC73.Cases`, which only imports the 14 case modules, cannot be replayed in a single process: it was killed
by the operating system (exit 137, after 75 s) on this 15 GB box (`logs/leanchecker.log`). It is therefore not replayed; CI does one module per matrix entry.
The replay is supplementary to `#print axioms`.

## Pinned versions
* `lean-toolchain`: `leanprover/lean4:v4.37.0-rc2` (Lean commit 97c12b4b3a30da846df0acb6ea9bedffa21428ea)
* `lake-manifest.json`: mathlib commit `0c200c9b54fe785fbaeea52be8f47c60245788bc` and its dependencies, all by commit.

## Build
```bash
lake exe cache get        # prebuilt mathlib for the pinned commit
lake build                # framework + 14 cases + sanity tests
lake env lean Axioms.lean
python3 tools/gen_cases.py && git diff --exit-code CoveringC73/Cases   # data/Lean in sync
```
On the build box, `.lake/packages` was a symlink to the sibling `PairCover` mathlib checkout (same manifest). It is
not included in the archive. Clean-build time and per-module times are in `logs/build.log`.

## CI (`ci/pair-covering-exact-values.yml`)
This is a drop-in workflow for `.github/workflows/pair-covering-exact-values.yml` of the repository. It keeps the `pure-python-checks` job
(now: `verify_all.sh --quick`, `tool/check_certificates.py` and `run_all_checks.sh` for all fourteen cases), **extends** the Lean job
(pinned versions, `gen_cases.py` in sync, `lake build`, axioms, forbidden-token grep), and adds the job `lean-kernel-replay`, a matrix with one entry per module
(27 entries) that builds the module and replays it with `tools/leanchecker_per_module.py` (wall-clock time and peak RAM are printed).
It assumes this directory is `pair-covering-exact-values/lean/CoveringC73` in the repository tree. The v5 revision of the workflow passed on GitHub Actions on PR #2 at head `06c5167` (jobs `pure-python-checks`, `lean-covering`, `lean-kernel-replay`; https://github.com/morganb180/ai-covering-designs/pull/2, merged as `7e4ae52`). Run logs are not part of this archive; **the v6 files have not yet been run on GitHub**.

## Witnesses vs `designs_real/`
Identical block lists: (73,17) `c_73_17_2.html`; (46,13), (52,14), (69,19), (80,22) (html/txt); (67,18), (70,15),
(73,13) and (48,13) (`ljcr121_*.txt`).
Not matched to a file: (36,10) and (66,18) (our doubled constructions), (56,15) (derived from the 57,15 design),
(62,17) (our SA design, seed 2) and (65,14) (Canli repository, commit ad8554a). The LJCR pages for these list no blocks.
Soundness doesn't depend on provenance: Lean checks whatever blocks are in the files.

## Not done / caveats
* The checkers require `E ≥ 1` and `E < v`. These hold in all 14 cases, but zero degree excess (`E = 0`, every point of minimum degree; a perfect covering only if also `s0 = 0`) is outside them.
* `leanchecker` on the `CoveringC73.Cases` aggregator runs out of memory in one process (see above); it is replaced by the per-module replay, which passes for all 27 modules.
* The v6 files have not yet been run on GitHub CI. The v5 workflow passed on PR #2 at head `06c5167` (https://github.com/morganb180/ai-covering-designs/pull/2); run logs are not in the archive.
* v5 archive note: `tools/leanchecker_per_module.py`, `logs/leanchecker_per_module.log` and the extended `ci/pair-covering-exact-values.yml` were added to this snapshot when the v5 archive was assembled; the Lean sources, `certs/`, `witnesses/`, `lakefile.toml`, `lean-toolchain` and `lake-manifest.json` are unchanged from `lean-covering-v2.tgz`.
