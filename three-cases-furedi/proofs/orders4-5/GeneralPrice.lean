import AffinePrice

namespace GeneralPrice

/-- The same split-plane prices remain valid with up to q-2 missing
ordinary lines, once the two special supports and the geometry are present. -/
theorem split_price_omissions (q a s c : ℤ) (hq : 4≤q) (ha : 0≤a)
    (hs : 0≤s) (hc : 0≤c) (hsl : s≤q) (hsize : q+1≤a+s+c)
    (hzero : s=0 → a=2) (hD : (q-c)*(q-s)≤q-2) :
    q*(2*q+1) ≤ q*a+2*q*s+(2*q-1)*c := by
  by_cases h0 : s=0
  · have H : q≤c := by
      by_contra! h
      have h' := mul_le_mul_of_nonneg_right (show 1≤q-c by omega) (show 0≤q-s by omega)
      rw [one_mul,h0,sub_zero] at h'
      rw [h0,sub_zero] at hD
      omega
    rw [hzero h0,h0,mul_zero,add_zero]
    have h' := mul_le_mul_of_nonneg_left H (show 0≤2*q-1 by omega)
    nlinarith only [h']
  by_cases h1 : s=q
  · subst s
    have h' := mul_le_mul_of_nonneg_left (show 1≤a+c by omega) (show 0≤q by omega)
    have H := mul_nonneg (show 0≤q-1 by omega) hc
    nlinarith only [h',H]
  have H : q-s+1≤c := by
    by_contra! h
    have G := mul_le_mul_of_nonneg_right (show s≤q-c by omega) (show 0≤q-s by omega)
    have I := mul_nonneg (show 0≤s-1 by omega) (show 0≤q-s-1 by omega)
    nlinarith only [G,I,hD]
  have H' := mul_le_mul_of_nonneg_left H (show 0≤2*q-1 by omega)
  have HA := mul_nonneg (show 0≤q by omega) ha
  have hs' : 1≤s := by omega
  nlinarith only [H',HA,hs']

/-- The q-1 budget no longer implies the scalar conclusion. This is a
profile-level control, not a realizable hypergraph counterexample. -/
theorem next_budget_false (q : ℤ) (hq : 4≤q) :
    let a : ℤ := 1
    let s : ℤ := 1
    let c : ℤ := q-1
    q+1≤a+s+c ∧ (q-c)*(q-s)≤q-1 ∧ q*a+2*q*s+(2*q-1)*c < q*(2*q+1) := by
  dsimp
  constructor
  · omega
  · constructor <;> nlinarith

end GeneralPrice
#print axioms GeneralPrice.split_price_omissions
#print axioms GeneralPrice.next_budget_false
