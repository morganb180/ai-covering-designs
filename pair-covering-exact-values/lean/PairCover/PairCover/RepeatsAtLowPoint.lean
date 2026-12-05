import Mathlib

/-!
# (F2) for a single low point

If the blocks `B i` (`i : Fin r`), each of size `k` and each containing `y`, together cover all `v`
points, then the points of `B 0` met again by the other blocks are repeats at `y`, and there are at most
`r (k-1) - (v-1)` of them. This is the counting behind fact (F2) of the local block lemma.
-/

open Finset

namespace PairCover

theorem repeats_at_low_point {α : Type*} [DecidableEq α] (V : Finset α) (y : α) (r k : ℕ)
    (B : Fin (r + 1) → Finset α) (hy : ∀ i, y ∈ B i) (hk : ∀ i, (B i).card = k)
    (hcov : V ⊆ univ.biUnion B) :
    V.card + ∑ i ∈ univ.erase (0 : Fin (r + 1)), ((B i ∩ B 0).erase y).card ≤ (r + 1) * (k - 1) + 1 := by
  classical
  -- the union of the blocks is B 0 together with the parts of the other blocks outside B 0
  have hU : univ.biUnion B ⊆ B 0 ∪ (univ.erase (0 : Fin (r + 1))).biUnion (fun i => B i \ B 0) := by
    intro p hp
    simp only [mem_biUnion, mem_univ, true_and] at hp
    obtain ⟨i, hi⟩ := hp
    by_cases h0 : p ∈ B 0
    · exact mem_union_left _ h0
    · refine mem_union_right _ (mem_biUnion.2 ⟨i, ?_, mem_sdiff.2 ⟨hi, h0⟩⟩)
      exact mem_erase.2 ⟨fun h => h0 (h ▸ hi), mem_univ _⟩
  have hcard : V.card ≤ k + ∑ i ∈ univ.erase (0 : Fin (r + 1)), (B i \ B 0).card := by
    calc V.card ≤ (B 0 ∪ (univ.erase (0 : Fin (r + 1))).biUnion (fun i => B i \ B 0)).card :=
          card_le_card (hcov.trans hU)
      _ ≤ (B 0).card + ((univ.erase (0 : Fin (r + 1))).biUnion (fun i => B i \ B 0)).card :=
          card_union_le _ _
      _ ≤ k + ∑ i ∈ univ.erase (0 : Fin (r + 1)), (B i \ B 0).card := by
          rw [hk 0]; exact Nat.add_le_add_left card_biUnion_le _
  -- for each other block, |B i \ B 0| + |(B i ∩ B 0) \ {y}| = k - 1
  have hsplit : ∀ i, (B i \ B 0).card + ((B i ∩ B 0).erase y).card + 1 = k := by
    intro i
    have hyI : y ∈ B i ∩ B 0 := mem_inter.2 ⟨hy i, hy 0⟩
    have h1 : ((B i ∩ B 0).erase y).card + 1 = (B i ∩ B 0).card := card_erase_add_one hyI
    have h2 : (B i \ B 0).card + (B i ∩ B 0).card = (B i).card := card_sdiff_add_card_inter _ _
    rw [hk i] at h2; omega
  have hsum : ∑ i ∈ univ.erase (0 : Fin (r + 1)), ((B i \ B 0).card + ((B i ∩ B 0).erase y).card)
      = r * (k - 1) := by
    rw [sum_congr rfl (fun i _ => show (B i \ B 0).card + ((B i ∩ B 0).erase y).card = k - 1 by
      have := hsplit i; omega)]
    simp [card_erase_of_mem (mem_univ _)]
  rw [sum_add_distrib] at hsum
  have hk1 : 1 ≤ k := by have := hsplit 0; omega
  have : (r + 1) * (k - 1) + 1 = r * (k - 1) + k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp; ring
  omega

end PairCover
