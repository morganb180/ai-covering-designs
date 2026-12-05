import Mathlib

/-!
# Arithmetic of the hand proof of C(73,17,2) = 23 (cases A = 17, A = 16 and the final count)

`(a - 3)(a - 4) ≥ 0` for every integer `a` gives `a² ≥ 7a - 12`, so for any 21 non-negative integers
summing to `4A` we get `∑ a² ≥ 28A - 252`. With `A = 17` this is the exact balanced minimum 224 > 204 = 12A;
with `A = 16` it is 196 > 192.
-/

open Finset

namespace PairCover

lemma sq_ge (a : ℕ) : 7 * a ≤ a * a + 12 := by
  rcases Nat.lt_or_ge a 4 with h | h
  · interval_cases a <;> norm_num
  · nlinarith

theorem sum_sq_lower (a : Fin 21 → ℕ) : 7 * (∑ j, a j) ≤ (∑ j, a j * a j) + 252 := by
  have := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 21))) => sq_ge (a j))
  simpa [mul_sum, sum_add_distrib] using this

/-- Case A = 17 of the local lemma: (i) `∑ a = 68` and (iii) `∑ a² + ∑ a c ≤ 12 A = 204` are incompatible. -/
theorem case_A17 (a c : Fin 21 → ℕ) (h1 : ∑ j, a j = 68)
    (h3 : ∑ j, a j * a j + ∑ j, a j * c j ≤ 204) : False := by
  have := sum_sq_lower a; omega

/-- Case A = 16: `∑ a = 64` and `∑ a² + ∑ a c ≤ 192` are incompatible. -/
theorem case_A16 (a c : Fin 21 → ℕ) (h1 : ∑ j, a j = 64)
    (h3 : ∑ j, a j * a j + ∑ j, a j * c j ≤ 192) : False := by
  have := sum_sq_lower a; omega

/-- The 224 bound is attained (five 4s and sixteen 3s), so it is the exact balanced minimum. -/
example : (5 * 4 * 4 + 16 * 3 * 3 : ℕ) = 224 ∧ 5 * 4 + 16 * 3 = 68 := by norm_num

/-- Final count: 5 blocks with at least 4 non-low points each need 20 non-low slots,
but at most 9 non-low points plus 8 repeated slots = 17 are available. -/
theorem final_count (h : Fin 5 → ℕ) (hh : ∀ i, 4 ≤ h i) (hav : ∑ i, h i ≤ 9 + 8) : False := by
  have : ∑ _i : Fin 5, 4 ≤ ∑ i, h i := sum_le_sum (fun i _ => hh i)
  simp at this; omega

end PairCover
