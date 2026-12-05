import Mathlib

/-!
# Repeated-point accounting for the knapsack count (Lemma 3 of the preprint)

Setting: a low point `x` lies in `r₀` blocks. Over those blocks, each non-low point `z ∈ N`
occurs `m z ≥ 1` times and has extra degree `t z = deg z - r₀ ≥ 1`. Low points carry no extra degree,
so `E = ∑ t`. The number of repeated non-low slots is `D = ∑ (m z - 1)`, and the total extra degree
seen in those blocks is `∑ m z * t z`.
-/

open Finset

namespace PairCover

/-- `E + D ≤ ∑ m t ≤ E + D (E - H + 1)` with `H = |N|`. -/
theorem accounting {ι : Type*} [DecidableEq ι] (N : Finset ι) (t m : ι → ℕ)
    (ht : ∀ z ∈ N, 1 ≤ t z) (hm : ∀ z ∈ N, 1 ≤ m z) :
    (∑ z ∈ N, t z) + (∑ z ∈ N, (m z - 1)) ≤ ∑ z ∈ N, m z * t z ∧
    ∑ z ∈ N, m z * t z ≤
      (∑ z ∈ N, t z) + (∑ z ∈ N, (m z - 1)) * ((∑ z ∈ N, t z) + 1 - N.card) := by
  have key : ∀ z ∈ N, m z * t z = t z + (m z - 1) * t z := by
    intro z hz
    obtain ⟨j, hj⟩ : ∃ j, m z = j + 1 := ⟨m z - 1, by have := hm z hz; omega⟩
    rw [hj]; simp only [Nat.add_sub_cancel]; ring
  have hsum : ∑ z ∈ N, m z * t z = ∑ z ∈ N, t z + ∑ z ∈ N, (m z - 1) * t z := by
    rw [← sum_add_distrib]; exact sum_congr rfl key
  -- every single extra degree is at most `E - (H - 1)`
  have tle : ∀ z ∈ N, t z + N.card ≤ (∑ y ∈ N, t y) + 1 := by
    intro z hz
    have h1 : t z + ∑ y ∈ N.erase z, t y = ∑ y ∈ N, t y := add_sum_erase N t hz
    have h2 : (N.erase z).card ≤ ∑ y ∈ N.erase z, t y := by
      calc (N.erase z).card = ∑ y ∈ N.erase z, 1 := by simp
        _ ≤ ∑ y ∈ N.erase z, t y := sum_le_sum (fun y hy => ht y (mem_of_mem_erase hy))
    have h3 : (N.erase z).card + 1 = N.card := card_erase_add_one hz
    omega
  constructor
  · rw [hsum]
    have : ∑ z ∈ N, (m z - 1) ≤ ∑ z ∈ N, (m z - 1) * t z :=
      sum_le_sum (fun z hz => by simpa using Nat.mul_le_mul_left (m z - 1) (ht z hz))
    omega
  · rw [hsum]
    have h : ∑ z ∈ N, (m z - 1) * t z ≤
        ∑ z ∈ N, (m z - 1) * ((∑ y ∈ N, t y) + 1 - N.card) :=
      sum_le_sum (fun z hz => Nat.mul_le_mul_left _ (by have := tle z hz; omega))
    rw [← sum_mul] at h
    omega

/-- Slot count: `q` low slots and `∑ m` non-low slots fill `v - 1 + s₀ = (L - 1) + H + s₀` slots,
every other low point occurs (`L - 1 ≤ q`), every non-low point occurs (`m ≥ 1`).
Then `q ≤ L - 1 + s₀` and `D := L - 1 + s₀ - q` equals `∑ (m - 1)`. -/
theorem slots {ι : Type*} (N : Finset ι) (m : ι → ℕ) (hm : ∀ z ∈ N, 1 ≤ m z)
    (L s₀ q : ℕ) (hq : L - 1 ≤ q)
    (htot : q + ∑ z ∈ N, m z = (L - 1) + N.card + s₀) :
    L - 1 ≤ q ∧ q ≤ L - 1 + s₀ ∧ L - 1 + s₀ - q = ∑ z ∈ N, (m z - 1) := by
  have hsplit : ∑ z ∈ N, m z = ∑ z ∈ N, (m z - 1) + N.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl (fun z hz => by have := hm z hz; omega)
  refine ⟨hq, by omega, by omega⟩

/-- `H = 0` case: if there are no non-low points then `E = 0` and `D = 0`. -/
theorem no_nonlow {ι : Type*} (N : Finset ι) (t m : ι → ℕ) (hN : N = ∅) :
    ∑ z ∈ N, t z = 0 ∧ ∑ z ∈ N, (m z - 1) = 0 := by
  subst hN; simp

end PairCover
