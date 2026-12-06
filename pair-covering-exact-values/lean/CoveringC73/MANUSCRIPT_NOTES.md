# Manuscript notes: simplifications found during the Lean formalization

For the paper owner. Don't edit `preprint/main.tex` from here; the LaTeX is in `manuscript_snippet.tex`.
Every statement below is machine-checked in this project unless marked *(not formalized)*.

## 1. A linear-inequality proof of C(73,17,2) = 23 (Morgan asked for this to be adopted)

Notation: 22 blocks of size 17 cover the pairs of a 73-set. Degrees satisfy `d ≥ r0 = 5`, the total excess
is `E = 22·17 − 73·5 = 9`, so at most 9 points are non-low (`d ≥ 6`) and at least 64 are low (`d = 5`).

**Lemma (every block has at least 4 non-low points).** Suppose a block `B0` has `h ≤ 3` non-low and
`A = 17 − h ≥ 14` low points. For each of the other 21 blocks `j`, let `a_j` and `c_j` count the low and
non-low points of `B0` in block `j`. Then (i) `Σ a_j = 4A`, (ii) `Σ c_j ≥ 5h` and `c_j ≤ h`, and (iii)
`Σ a_j(a_j + c_j) ≤ 12A`. For (iii), each low point `y ∈ B0` has `Σ_z λ(y,z) = 17·5 = 85` and meets each of
the 56 points outside `B0` at least once, so `Σ_{z∈B0} λ(y,z) ≤ 29`, i.e. `Σ_{j∋y} |B_j ∩ B0| ≤ 12`.
Because `(a−2)(a−3) ≥ 0` and `c ≤ 6`, every block satisfies `a² + ac ≥ 5a − 6 + c`. Summing over the 21 blocks
gives `12A ≥ 20A − 126 + 5h`, i.e. `8A + 5h ≤ 126`, which is impossible for `A + h = 17`, `h ≤ 3`.

**Finish.** A low point `x` lies in 5 blocks, which hold 80 slots for the other 72 points, so there are 8 repeats.
The non-low slots number at most `9 + 8 = 17`, but the lemma needs `5·4 = 20`. Contradiction.
*Equivalent finish:* each of the 5 blocks holds at most `13 − 1 = 12` other low points, i.e. at most 60, but
at least 63 other low points must be met.

Remarks for the text:
* The case split by `A ∈ {14,…,17}` and by `m`, and the balanced minimum (224 > 204, etc.), are no longer
  needed. The single tangent line `a² ≥ 5a − 6` replaces them.
* The lemma holds for **every** block, not only blocks through a low point (`h ≤ 3` already forces 14 low points).
* Lean: `CoveringC73/Lower.lean` (`local_lemma`, `no_family`); main theorem `coveringNumber_73_17_2`.

## 2. The general method as an integer-linear certificate (thirteen values; the fourteenth is in §4)

**Cleaner form of the local conditions (F2).** For any block `B0` with `A` low points, `h = k − A` non-low
points of total excess `e`, and the other `b − 1` blocks with `a_j`, `c_j`, `n_j = a_j + c_j`:

* `0 ≤ a_j ≤ A`, `0 ≤ c_j ≤ h`, `Σ a_j = (r0−1)A`, `Σ c_j = (r0−1)h + e`,
* `Σ a_j n_j ≤ A(k r0 − v)` (repeats at low points), and `Σ n_j² ≤ k(k r0 − v + e)` (repeats at all points of `B0`).

These are equivalent to the paper's `Σ a_j(a_j+c_j−1) ≤ s0 A` and `Σ n_j(n_j−1) ≤ k s0 + (k−1)e`, since
`k r0 − v = s0 + r0 − 1`. Both come from one identity: for `y ∈ B0`,
`Σ_{z∈B0} λ(y,z) + (v − k) ≤ k·d(y)` (`row_bound`).

**Lagrangian certificates replace the dynamic program for the local lemma.** The system is separable over
`j`. For multipliers `m1, m2 ≥ 0` and `ℓa, ℓc ∈ ℤ`, let
`g(a,c) = m1·a(a+c) + m2·(a+c)² − ℓa·a − ℓc·c` and `β = min g` over the box `[0,A]×[0,h]`. Summing over the
`b − 1` blocks shows the system is infeasible whenever
`(b−1)β > m1·A(k r0 − v) + m2·k(k r0 − v + e) − ℓa(r0−1)A − ℓc((r0−1)h + e)`.
The `(73,17)` tangent line is the instance `m1 = 1, m2 = 0, ℓa = 5, ℓc = 1, β = −6`.
The multipliers were found with an LP (scipy/HiGHS, `certs/gencert.py`), rounded to integers, and re-checked
exactly in Python and in Lean. **In all thirteen pooled cases these certificates suffice (no DP certificate was needed); the fourteenth case, (48,13), needs seven additional per-point certificates (§4). Counts: 6 to 16 pooled certificates per case, 162 in total over the fourteen cases.**
(In `(73,17)` the second constraint is never used, i.e. `m2 = 0` everywhere.)

**F3 with intervals.** The surviving profiles, for each `A`, form an interval `[lo_A, hi_A]` of excess values.
The final count is a knapsack over the `r0` blocks through a low point, with
`q = Σ(A_i − 1)`, `D = (k−1) r0 − H − q` (repeated non-low slots) and `E + D ≤ Σ e_i ≤ E + D(E + 1 − H)`.
The slot identity `q + D + H = (k−1) r0` replaces the version with `s0` and `L`.

**Further simplifications** (from `certs/` analysis; the Lean proofs use the general checker, not these shortcuts):
* In **six** cases the count alone finishes, with no excess bookkeeping: `r0(A_max − 1) < v − E − 1`.
  These are (73,17), (36,10), (46,13), (56,15), (66,18) and (80,22).
* In the other seven ((52,14), (69,19), (67,18), (70,15), (73,13), (62,17), (65,14)), only the **lower** excess
  bounds `lo_A` are needed. The upper bounds `hi_A` are never used.

| case | b ruled out | r0 | s0 | E | A_max | allowed A:[lo,hi] | certificates |
|---|---|---|---|---|---|---|---|
| C(73,17,2) = 23 | 22 | 5 | 8 | 9 | 12 | 8:[9,9], 9:[8,9], 10:[7,9], 11:[6,9], 12:[5,5] | 6 (6 with m2=0) |
| C(36,10,2) = 18 | 17 | 4 | 1 | 26 | 3 | 1:[9,26], 2:[8,26], 3:[7,26] | 7 (4 with m2=0) |
| C(46,13,2) = 17 | 16 | 4 | 3 | 24 | 6 | 1:[12,24], 2:[11,24], 3:[10,24], 4:[9,24], 5:[8,24], 6:[7,21] | 8 (5 with m2=0) |
| C(52,14,2) = 19 | 18 | 4 | 1 | 44 | 3 | 1:[13,44], 2:[12,44], 3:[13,44] | 12 (5 with m2=0) |
| C(56,15,2) = 19 | 18 | 4 | 1 | 46 | 3 | 1:[14,46], 2:[13,46], 3:[16,46] | 13 (6 with m2=0) |
| C(66,18,2) = 18 | 17 | 4 | 3 | 42 | 5 | 1:[17,42], 2:[16,42], 3:[15,42], 4:[14,42], 5:[15,42] | 14 (8 with m2=0) |
| C(69,19,2) = 18 | 17 | 4 | 4 | 47 | 7 | 1:[18,47], 2:[17,47], 3:[16,47], 4:[15,47], 5:[14,47], 6:[14,47], 7:[24,30] | 15 (6 with m2=0) |
| C(80,22,2) = 18 | 17 | 4 | 5 | 54 | 7 | 1:[21,54], 2:[20,54], 3:[19,54], 4:[18,54], 5:[17,54], 6:[16,54], 7:[17,54] | 16 (7 with m2=0) |
| C(67,18,2) = 19 | 18 | 4 | 2 | 56 | 4 | 1:[17,56], 2:[16,56], 3:[15,56], 4:[20,56] | 15 (8 with m2=0) |
| C(70,15,2) = 28 | 27 | 5 | 1 | 55 | 4 | 1:[14,55], 2:[13,55], 3:[12,55], 4:[18,55] | 12 (6 with m2=0) |
| C(73,13,2) = 39 | 38 | 6 | 0 | 56 | 5 | 1:[12,56], 2:[11,56], 3:[10,56], 4:[11,56], 5:[20,56] | 10 (5 with m2=0) |
| C(62,17,2) = 18 | 17 | 4 | 3 | 41 | 6 | 1:[16,41], 2:[15,41], 3:[14,41], 4:[13,41], 5:[12,41], 6:[19,34] | 13 (7 with m2=0) |
| C(65,14,2) = 28 | 27 | 5 | 1 | 53 | 4 | 1:[13,53], 2:[12,53], 3:[11,53], 4:[14,53] | 11 (5 with m2=0) |
| C(48,13,2) = 19 | 18 | 4 | 1 | 42 | 3 | 1:[12,42], 2:[11,42], 3:[12,42] | 10 (5 with m2=0) + 7 per-point (F4, N-split) |

## 3. Lean architecture, for a "Formal verification" paragraph
* Definitions: indexed families `Fin b → Finset (Fin v)`, blocks of size exactly `k`, `coveringNumber = sInf`.
  Well-posedness holds for `t ≤ k ≤ v`, and padding works by repeating a block.
* General lemmas for any `(v, k, b, r0)` with `2 ≤ k ≤ v` and `(k−1)(r0−1) + 1 < v`: F1, `Σ eps = bk − v r0`,
  `|NL| ≤ E`, a low point exists when `E < v`, F2 (`local_lemma`) and F3 with the accounting lemma (`accounting`).
* A verified checker `caseOK` (`not_covers_of_caseOK`). It checks each certificate's box inequality, the coverage
  of every `(A, e)`, and the F3 enumeration. That enumeration is computed by the checker itself (min/max over all
  `r0`-tuples), and `dp_sound` proves it complete, so no transition list is trusted.
* Every upper bound is an explicit design, checked by `decide +kernel`.
* `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`, for all 28 final theorems
  (`coveringNumber` and `IsLeast` for each of the 14 values). There is no `native_decide`.
* Fourteenth value: `caseOK4` extends `caseOK` with per-point certificates (§4).
* The checker requires `E ≥ 1`, which holds in all cases. `E = 0` (zero degree excess: every point has minimum degree; a perfect covering only if also `s0 = 0`) isn't covered by it.

## 4. The fourteenth value, C(48,13,2) = 19: per-point certificates with an integer split (formalized)

Parameters: `b = 18`, `r0 = 4`, `s0 = 1`, `E = 42`. The pooled certificates (F2) leave `A = 1: e ≥ 12`,
`A = 2: e ≥ 11` and `A = 3: e ≥ 10` open, and then F3 leaves `L ∈ {6,…,9}`. To close the case it is
enough to refute the two cells `(A, e) = (3, 10)` and `(3, 11)`: with `A = 3: e ≥ 12`, F3 has no survivor.
The cell `(3,12)` used in `tool/promoted_check.py` is not needed.

**Per-point system (F4), pooled by excess class.** For `y ∈ B0` with degree `d(y) = r0 + t_y`:
`Σ_{j ≠ 0, y ∈ B_j} n_j + v ≤ k·d(y)` and `#{j ≠ 0 : y ∈ B_j} = d(y) − 1`. Sum these over each class separately:
low points (`t = 0`, `A` of them), `t = 1` (`m1` points) and `t ≥ 2` (`m2` points with total excess `T2`). This gives
`Σ a_j n_j + A v ≤ k r0 A`, `Σ c1_j n_j + m1 v ≤ k (r0+1) m1`, `Σ c2_j n_j + m2 v ≤ k (r0 m2 + T2)`, plus the three
count equations. Here `m1 + m2 = k − A`, `m1 + T2 = e`, `T2 ≥ 2 m2`, and `T2 = 0` if `m2 = 0`.
(F2 is the special case with one class for all non-low points, plus the sum over all points.)

**Integer split.** Let `N` be the number of other blocks that meet the low points of `B0`. Adding a term
`ν·[a ≥ 1]` to the Lagrangian contributes `ν N` to the bound, so a certificate can be specialized to a range of `N`.

* Cell `(3,11)`: the only class split is `m1 = 9`, `m2 = 1`, `T2 = 2`. A single certificate refutes it, with
  `μa = 89, μ1 = 11, μ2 = 0, ℓa = 267, ℓ1 = 89, ℓ2 = 44, β = −180`. The split into `t = 1` and `t = 2` is what makes
  it work. With the non-low points pooled into one class, the LP is feasible.
* Cell `(3,10)`: all ten non-low points have `t = 1`, so per-point classes give nothing new. The cell is
  **feasible for the LP** over the convex hull of block types, but it is integer-infeasible.
  Splitting on `N` fixes this: six certificates cover `N ∈ {0..3}, {4,5}, {6}, {7}, {8}, {9..17}`.
  *Hand version:* the 3 low points of `B0` lie in 9 other blocks in total and have `Σ a(n−1) ≤ 3`. A block with
  `a = 2` costs at least 2, and one with `a = 3` costs at least 6, so `N ≥ 8`.
  If `N = 8`, there is exactly one `a = 2` block, and the remaining budget 1 allows at most one non-low incidence
  in the blocks that meet the low points. So at least 39 non-low incidences fall in at most 9 other blocks, and
  convexity gives `Σ c(c−1) ≥ 3·20 + 6·12 = 132 > 130`.
  If `N ≥ 9`, at least 37 fall in at most 8 blocks, giving `≥ 5·20 + 3·12 = 136 > 130`.
* Lean: `General/PerPoint.lean` (`local_lemma4`, `cert4_sound`), `General/Checker4.lean` (`caseOK4`,
  `not_covers_of_caseOK4`) and `Cases/C48_13.lean`. Witness: `designs_real/ljcr121_48_13_2.txt`, the LJCR 19-block design.
* Negative tests (`Sanity.lean`): the checker rejects the data if the per-point certificates are removed, if the
  `N = 8` certificate is dropped, if the table uses the pooled-only `A = 3: e ≥ 10`, or if `b = 19`.
