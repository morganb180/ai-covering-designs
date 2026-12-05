import CoveringC73.Defs

/-!
# Upper bound: an explicit 23-block covering of the pairs of a 73-set by 17-sets

The blocks are Franco Atzeni's design (coveringrepository.com / LJCR entry for (73,17,2)), copied from
`pair_gaps/c73_17_2/witness23_atzeni.txt` with points renumbered `1..73 → 0..72`.

Both facts (every block has exactly 17 points; every pair of distinct points lies in a block) are checked by
`decide +kernel`: the Lean kernel itself evaluates the decision procedure. No `native_decide`, no compiled code
and no `Lean.ofReduceBool` axiom are involved.
-/

open Finset

namespace CoveringC73

/-- Atzeni's 23 blocks, points numbered 0..72. -/
def witnessList : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 68],
  [0, 4, 5, 7, 12, 19, 30, 36, 42, 51, 57, 64, 65, 68, 70, 71, 72],
  [0, 5, 7, 12, 16, 20, 23, 25, 33, 37, 40, 41, 54, 58, 61, 62, 68],
  [0, 5, 7, 12, 17, 21, 24, 29, 32, 35, 38, 43, 53, 55, 56, 59, 68],
  [0, 5, 7, 12, 22, 26, 27, 28, 34, 44, 45, 46, 47, 48, 49, 67, 68],
  [0, 18, 19, 31, 36, 39, 42, 50, 51, 52, 57, 60, 63, 66, 68, 69, 70],
  [1, 8, 15, 16, 27, 29, 30, 37, 42, 43, 45, 48, 51, 55, 58, 64, 71],
  [1, 8, 15, 17, 18, 20, 22, 34, 38, 39, 41, 59, 60, 62, 63, 67, 69],
  [1, 8, 15, 19, 24, 25, 28, 32, 36, 40, 44, 49, 53, 57, 61, 65, 72],
  [1, 8, 15, 21, 23, 26, 31, 33, 35, 46, 47, 50, 52, 54, 56, 66, 70],
  [2, 9, 14, 16, 19, 21, 22, 34, 35, 36, 37, 56, 57, 58, 65, 67, 72],
  [2, 9, 14, 17, 25, 26, 30, 38, 40, 42, 46, 47, 51, 59, 61, 64, 71],
  [2, 9, 14, 18, 23, 28, 29, 33, 39, 43, 44, 49, 54, 55, 60, 63, 69],
  [2, 9, 14, 20, 24, 27, 31, 32, 41, 45, 48, 50, 52, 53, 62, 66, 70],
  [3, 6, 11, 16, 18, 24, 26, 32, 37, 39, 46, 47, 53, 58, 60, 63, 69],
  [3, 6, 11, 17, 19, 23, 27, 33, 36, 38, 45, 48, 54, 57, 59, 65, 72],
  [3, 6, 11, 20, 21, 28, 30, 35, 41, 42, 44, 49, 51, 56, 62, 64, 71],
  [3, 6, 11, 22, 25, 29, 31, 34, 40, 43, 50, 52, 55, 61, 66, 67, 70],
  [4, 10, 13, 16, 17, 28, 31, 37, 38, 44, 49, 50, 52, 58, 59, 66, 70],
  [4, 10, 13, 18, 21, 25, 27, 35, 39, 40, 45, 48, 56, 60, 61, 63, 69],
  [4, 10, 13, 19, 20, 26, 29, 36, 41, 43, 46, 47, 55, 57, 62, 65, 72],
  [4, 10, 13, 22, 23, 24, 30, 32, 33, 34, 42, 51, 53, 54, 64, 67, 71],
  [5, 7, 12, 18, 30, 31, 39, 50, 52, 60, 63, 64, 65, 66, 69, 71, 72]]

/-- Block `i` of the witness, as a subset of `Fin 73`. -/
def witness (i : Fin 23) : Finset (Fin 73) :=
  univ.filter (fun x : Fin 73 => x.val ∈ witnessList.getD i.val [])

set_option maxRecDepth 100000 in
theorem witness_card : ∀ i : Fin 23, (witness i).card = 17 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witness_covers_pairs :
    ∀ x y : Fin 73, x ≠ y → ∃ i : Fin 23, x ∈ witness i ∧ y ∈ witness i := by
  decide +kernel

theorem witness_isCovering : IsCovering 73 17 2 23 witness :=
  (isCovering_two_iff witness).mpr ⟨witness_card, witness_covers_pairs⟩

theorem covers_73_17_2_23 : Covers 73 17 2 23 := ⟨witness, witness_isCovering⟩

/-- `C(73,17,2) ≤ 23`. -/
theorem coveringNumber_73_17_2_le : coveringNumber 73 17 2 ≤ 23 :=
  coveringNumber_le covers_73_17_2_23

end CoveringC73
