# CoveringC73: a machine-checked proof that C(73,17,2) = 23 (Lean 4 + mathlib)

Version v1, 5 Dec 2026. Built for independent review. **Not published or submitted anywhere.**

## Main theorem (verbatim)

```lean
theorem coveringNumber_73_17_2 : coveringNumber 73 17 2 = 23
theorem isLeast_73_17_2 : IsLeast {b | Covers 73 17 2 b} 23
```
(namespace `CoveringC73`, file `CoveringC73/Main.lean`). The second form avoids `sInf` entirely: 23 blocks suffice,
and no number of blocks below 23 works.

## Definitions (`CoveringC73/Defs.lean`, verbatim)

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

## Proof structure

| file | content |
|---|---|
| `CoveringC73/Defs.lean` | definitions, well-posedness, padding, t = 2 reformulation |
| `CoveringC73/Upper.lean` | Atzeni's 23 blocks (`witnessList`, from `witness23_atzeni.txt` with points renumbered 1..73 → 0..72); `witness_card` (all 23 blocks have 17 points) and `witness_covers_pairs` both proved by **`decide +kernel`** |
| `CoveringC73/Lower.lean` | `not_covers_73_17_2_22 : ¬ Covers 73 17 2 22`, a full formalization of the hand proof |
| `CoveringC73/Main.lean` | the two main theorems |
| `Axioms.lean` | `#check` / `#print axioms` for the final theorems and every main lemma |

### Lower bound (`Lower.lean`), from the definitions only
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

### Upper bound and `native_decide`
**No `native_decide` is used anywhere.** Both witness facts are proved by `decide +kernel`: the kernel itself evaluates
the `Decidable` instances (about 30 s). No `Lean.ofReduceBool` and no compiled code are involved; `#print axioms` confirms
it below. The trusted base is the Lean 4 kernel, including its built-in GMP acceleration of `Nat` literals and operations,
which every Lean proof relies on. A script (`logs/witness_match.log`) confirmed that the Lean block list equals `witness23_atzeni.txt`
shifted by 1. That doesn't matter for soundness, since the theorem is about whatever blocks are in the file.

## Axioms (`lake env lean Axioms.lean`, full log in `logs/axioms.log`)

```
coveringNumber_73_17_2 : coveringNumber 73 17 2 = 23
isLeast_73_17_2 : IsLeast {b | Covers 73 17 2 b} 23
Lower.no_family : ∀ (B : Fin 22 → Finset (Fin 73)),
  (∀ (i : Fin 22), (B i).card = 17) → (∀ (x y : Fin 73), x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) → False
'CoveringC73.coveringNumber_73_17_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.isLeast_73_17_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.not_covers_73_17_2_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.Lower.no_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.Lower.local_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.Lower.card_NL_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.Lower.deg_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.Lower.sum_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.Lower.star' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.coveringNumber_73_17_2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.witness_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.witness_covers_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.witness_isCovering' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.covers_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.coveringNumber_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.Covers.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.isCovering_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoveringC73.lt_coveringNumber_of_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Only the three standard axioms appear: `propext`, `Classical.choice` and `Quot.sound`. There is no `sorryAx`, no
`Lean.ofReduceBool` and no custom axiom.

**Source scan** (`logs/forbidden_grep.log`): `grep -rnE "sorry|admit|axiom|native_decide|ofReduceBool|implemented_by|extern|unsafe|opaque"`
over all `.lean` sources matches only prose in the `Upper.lean` docstring and the `#print axioms` lines of `Axioms.lean`.

**Independent kernel replay** (`logs/leanchecker.log`): `lake env leanchecker <module>` (the `leanchecker` shipped with the
toolchain) was run on all four modules. Each exited 0 with no errors, and the Upper module took about 17 s of CPU, consistent
with re-checking the `decide` proofs. I haven't independently audited what `leanchecker` covers; treat this as supplementary to
`#print axioms`.

## Pinned versions
* `lean-toolchain`: `leanprover/lean4:v4.37.0-rc2` (Lean commit 97c12b4b3a30da846df0acb6ea9bedffa21428ea)
* `lakefile.toml`: mathlib `rev = "v4.37.0-rc2"`; `lake-manifest.json` pins mathlib to commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`, plus its
  dependencies (batteries, aesop, Qq, proofwidgets, plausible, importGraph, LeanSearchClient, Cli), all by commit.

## Build instructions
```bash
# with elan installed (https://github.com/leanprover/elan)
tar xzf lean-c73-17-2-v1.tgz && cd CoveringC73
lake exe cache get        # download prebuilt mathlib oleans for the pinned commit (needs network)
lake build                # builds the 4 modules of this project
lake env lean Axioms.lean # prints the theorem statements and their axioms
```
On the build box, `.lake/packages` was a symlink to the already-built mathlib checkout of the sibling `PairCover` project
(same manifest). It isn't included in the archive.

## Build log (clean: `rm -rf .lake/build && time lake build`; full log in `logs/build.log`)
Lake's "imports Mathlib … consider adding `module`" warnings are omitted below (they are harmless; the full log keeps them).
```
2026-12-05T17:07:56+02:00
Lean (version 4.37.0-rc2, x86_64-unknown-linux-gnu, commit 97c12b4b3a30da846df0acb6ea9bedffa21428ea, Release)
Lake version 5.0.0-src+97c12b4 (Lean version 4.37.0-rc2)
nproc=8
$ rm -rf .lake/build && time lake build
⚠ [18355/18365] Built CoveringC73.Defs (4.3s)
⚠ [18356/18365] Ran CoveringC73.Defs:irArts
⚠ [18357/18365] Built CoveringC73.Lower (5.2s)
⚠ [18358/18365] Ran CoveringC73.Lower:irArts
⚠ [18359/18365] Built CoveringC73.Upper (34s)
⚠ [18360/18365] Ran CoveringC73.Upper:irArts
⚠ [18361/18365] Built CoveringC73.Main (5.0s)
⚠ [18362/18365] Ran CoveringC73.Main:irArts
⚠ [18363/18365] Built CoveringC73 (5.3s)
⚠ [18364/18365] Ran CoveringC73:irArts
Build completed successfully (18365 jobs).

real	0m56.631s
user	0m27.806s
sys	0m8.694s
```
**Build time:** about 57 s wall-clock for this project, on top of prebuilt mathlib. `Upper` takes 34 s because of the kernel
`decide`; `Defs`, `Lower`, `Main` and the root take about 4–5 s each, mostly loading mathlib.

## Completed vs. partial

**Completed and machine-checked (no sorry, standard axioms only):**
* Covering designs and covering numbers for general (v, k, t): definitions, well-posedness for t ≤ k ≤ v, padding by
  repeated blocks, and the t = 2 reformulation.
* `C(73,17,2) ≤ 23`: the explicit 23-block witness, checked by the kernel.
* `C(73,17,2) ≥ 23`: no 22-block covering, formalized end to end from the definitions.
* `coveringNumber 73 17 2 = 23` and `IsLeast {b | Covers 73 17 2 b} 23`.

**Not done (partial, or not started):**
* The general degree-counting method for arbitrary (v, k, b) (F1–F3 with r0, s0, E; the existence of a low point when
  0 ≤ E < v; the general accounting lemma of preprint §2.3). Here it's formalized only for the instance (73, 17, 22).
  The lemmas are written so they generalize, but that generalization is not done.
* The other twelve exact values. Their lower bounds currently rest on the DP in `tool/standalone_check.py`, which is not
  formalized. See `FEASIBILITY_stage4.md` for the certificate-checker plan.
* The older `../PairCover` project (supporting inequalities only) is unchanged and superseded by this one for (73,17,2).

## Files
`CoveringC73/*.lean`, `CoveringC73.lean`, `Axioms.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`,
`witness23_atzeni.txt` (source block list, 1-based), `logs/` (build, axioms, grep, leanchecker), `FEASIBILITY_stage4.md`,
`SHA256SUMS`.

Witness provenance: Franco Atzeni (local search), as listed on coveringrepository.com and LJCR for (73,17,2).
