import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Exact numerical portions of the L14 proof, in units of 1/69.
The statements record the incidence hypotheses explicitly. -/
namespace L14Arithmetic

theorem minLow (n : ℕ) (H : ℚ) (hm : 69 - H ≤ 5 * (n : ℚ))
    (hH : H < 18) : 11 ≤ n := by
  by_contra hn
  have hn' : (n : ℚ) ≤ 10 := by exact_mod_cast (show n ≤ 10 by omega)
  linarith

theorem minimalDeficit (H : ℚ) (hH : H < 18) : H - 14 < 4 := by linarith

theorem lowCountMoments (e₀ e₁ e₂ : ℕ)
    (hs : e₁ + 2 * e₂ = 12) (hp : 7 ≤ e₂) : False := by omega

theorem noEmptyLow (l : ℚ) (hl : l < 21) (hw : 4 * 69 ≤ 13 * l) : False := by
  linarith

theorem noHigh (l : ℚ) (hl : 14 * l = 4 * 69)
    (hcap : 3 * 69 ≤ 14 * (4*l-69)) : False := by
  linarith

theorem oneHighTwelveSize (h s : ℚ) (hh : 9 < h) (hs : 5 ≤ s)
    (hsi : s = 5 ∨ 6 ≤ s) (hex : (s-4)*h < 18) : s = 5 := by
  rcases hsi with h5 | h6
  · exact h5
  exfalso
  have hp := mul_nonneg (show 0 ≤ s - 6 by linarith) (show 0 ≤ h by linarith)
  nlinarith

theorem oneHighTwelveBlock (l : ℚ) (hl : l < 21)
    (p : ℕ) (hc : 5*(p : ℚ)+9 ≤ l) : p ≤ 2 := by
  by_contra hn
  have hp : (3:ℚ) ≤ (p:ℚ) := by exact_mod_cast (show 3 ≤ p by omega)
  linarith

theorem oneHighTwelve (hi : ℕ) (hmeet : 12 ≤ hi) (hcap : hi ≤ 5 * 2) : False := by
  omega

theorem oneHighThirteenRankSizing (s : ℕ) (l h : ℚ) (hl : l < 21)
    (hcap : 69 - 3*l ≤ h) (hex : ((s:ℚ)-4)*h < 18) : s ≤ 6 := by
  by_contra hn
  have hs : (7 : ℚ) ≤ (s:ℚ) := by exact_mod_cast (show 7 ≤ s by omega)
  have hh : 6 < h := by linarith
  have hp := mul_nonneg (show 0 ≤ (s:ℚ)-7 by linarith) (show 0 ≤ h by linarith)
  nlinarith

theorem oneHighThirteenRankIncidences (s k : ℕ) (hs : s ≤ 6)
    (houtside : 14 - s = k) (hcount : 5*k + 13 ≤ 52) : False := by omega

-- Rank-free alternative, using the tight-low-only block lemma.
theorem oneHighThirteenNew (l h : ℚ) (s : ℕ) (hl : l < 21)
    (hex : ((s:ℚ)-4)*h < 18) (hh : h > 4)
    (hs : 5 ≤ s) (h5 : s = 5 → h < 9)
    (hout : s < 14 → 30-(h-4) ≤ l) : False := by
  have hs14 : s < 14 := by
    by_contra hn
    have Hs : (14:ℚ) ≤ (s:ℚ) := by exact_mod_cast (show 14 ≤ s by omega)
    have H := mul_nonneg (show 0 ≤ (s:ℚ)-14 by linarith) (show 0 ≤ h by linarith)
    nlinarith
  have hh' : 13 < h := by linarith [hout hs14]
  have hs5 : s = 5 := by
    by_contra hn
    have Hs : (6:ℚ) ≤ (s:ℚ) := by exact_mod_cast (show 6 ≤ s by omega)
    have H := mul_nonneg (show 0 ≤ (s:ℚ)-6 by linarith) (show 0 ≤ h by linarith)
    nlinarith
  linarith [h5 hs5]

theorem twoHighMinFive (s₁ s₂ : ℕ) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs₁ : 5 ≤ s₁) (hs₂ : 5 ≤ s₂) (hH : 9 < a+b)
    (hex : ((s₁:ℚ)-4)*a + ((s₂:ℚ)-4)*b < 18) : s₁ = 5 ∨ s₂ = 5 := by
  by_contra h
  push_neg at h
  obtain ⟨h₁,h₂⟩ := h
  have Hs₁ : (6:ℚ) ≤ (s₁:ℚ) := by exact_mod_cast (show 6 ≤ s₁ by omega)
  have Hs₂ : (6:ℚ) ≤ (s₂:ℚ) := by exact_mod_cast (show 6 ≤ s₂ by omega)
  have H₁ := mul_nonneg (show 0 ≤ (s₁:ℚ)-6 by linarith) ha
  have H₂ := mul_nonneg (show 0 ≤ (s₂:ℚ)-6 by linarith) hb
  nlinarith

theorem twoHighOtherMass (a b l : ℚ) (hl : l < 21)
    (hb : b ≤ 3) (p : ℕ) (hc : 5*(p:ℚ)+9-b ≤ l) : p ≤ 2 := by
  by_contra hn
  have hp : (3:ℚ) ≤ (p:ℚ) := by exact_mod_cast (show 3 ≤ p by omega)
  linarith

theorem twoHighLargerSizes (s : ℕ) (a b : ℚ)
    (h6 : 6 ≤ s) (hb : 3 < b) (hH : 9 < a+b)
    (hex : a + ((s:ℚ)-4)*b < 18) : s = 6 ∨ s = 7 := by
  have hs : s ≤ 7 := by
    by_contra hn
    have Hs : (8:ℚ) ≤ (s:ℚ) := by exact_mod_cast (show 8 ≤ s by omega)
    have H := mul_nonneg (show 0 ≤ (s:ℚ)-8 by linarith) (show 0 ≤ b by linarith)
    nlinarith
  omega

theorem twoHighOutside (s : ℕ) (a b D : ℚ)
    (hs : s = 6 ∨ s = 7) (hD : D = a+b-9) (ha : a < 9)
    (hex : a + ((s:ℚ)-4)*b < 18)
    (hcounts : 4*(10-(s:ℚ)) < 3*D) : False := by
  rcases hs with rfl | rfl <;> norm_num at hex hcounts <;> linarith

theorem finalCounts (z n₂ n₁ n₀ k : ℕ)
    (h₀ : n₀ = 4+z) (h₁ : n₁+2*z = 10) (h₂ : n₂ = z)
    (hl : 5*n₀+3*n₁+n₂ ≤ k) (h48 : k = 48) : False := by omega

#print axioms minLow
#print axioms lowCountMoments
#print axioms noEmptyLow
#print axioms noHigh
#print axioms oneHighTwelveSize
#print axioms oneHighTwelveBlock
#print axioms oneHighTwelve
#print axioms oneHighThirteenRankSizing
#print axioms oneHighThirteenRankIncidences
#print axioms oneHighThirteenNew
#print axioms twoHighMinFive
#print axioms twoHighOtherMass
#print axioms twoHighLargerSizes
#print axioms twoHighOutside
#print axioms finalCounts

end L14Arithmetic
