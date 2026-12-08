import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact arithmetic of equality saturation in the minimal-low branch.
Incidence assertions appear as explicit hypotheses: this file checks the
numerical implications and finite-sum saturation, not the plane
reconstruction or the conjecture. -/

open Finset BigOperators
namespace ReconstructionArithmetic

abbrev countBlocks (q : ℚ) : ℚ := q*q+q+2
abbrev totalMass (q : ℚ) : ℚ := q*(2*q*q+q+2)
abbrev blockCap (q : ℚ) : ℚ := q*(2*q+1)
abbrev lowCap (q : ℚ) : ℚ := 2*q-1

theorem excess_identity (q : ℚ) :
    countBlocks q * blockCap q - (q+1) * totalMass q = 2*q*q := by
  ring

theorem low_threshold (q : ℚ) :
    totalMass q - 2*q*q = ((q*q+1)*lowCap q)+1 := by
  ring

/-- At or below the proposed load cutoff, the high mass cap and individual low
weight cap force at least q²+2 low types. Strict load is not needed. -/
theorem minimum_low_count (q m : ℕ) (hq : 2 ≤ q) (H : ℚ)
    (hH : H ≤ 2*(q:ℚ)*(q:ℚ))
    (hmass : totalMass (q:ℚ) ≤ H + (m:ℚ) * lowCap (q:ℚ)) :
    q*q+2 ≤ m := by
  by_contra! h
  have hm : (m:ℚ) ≤ (q:ℚ)*(q:ℚ)+1 := by
    exact_mod_cast (show m ≤ q*q+1 by omega)
  have hc : 0 ≤ lowCap (q:ℚ) := by
    have Hq : (2:ℚ) ≤ (q:ℚ) := by exact_mod_cast hq
    unfold lowCap
    linarith
  have hb := mul_le_mul_of_nonneg_right hm hc
  linarith [low_threshold (q:ℚ)]

/-- Bound the deficit of the minimal q²+2 lows at the proposed cutoff. -/
theorem minimal_deficit_upper (q H D : ℚ)
    (hH : H ≤ 2*q*q) (hD : D = (q*q+2)*lowCap q - (totalMass q - H)) :
    D ≤ 2*q-2 := by
  have h : (q*q+2)*lowCap q - totalMass q + 2*q*q = 2*q-2 := by
    ring
  linarith

/-- Saturation at one overloaded low column. `D` is the total low deficit,
`Dcol` is its portion in the column, and `Y` is the high subtotal.
The conclusion includes exact occupancy, no positive high mass, full
concentration of deficits, and saturation of total weighted excess. -/
theorem overloaded_column_saturates (q p H E D Dcol Y L : ℚ)
    (hq : 2 ≤ q) (hp : q+2 ≤ p) (hY : 0 ≤ Y) (hcol : Dcol ≤ D)
    (hH : H ≤ E) (hE : E ≤ 2*q*q)
    (hD : D = (q*q+2)*lowCap q - (totalMass q - H))
    (hL : L = p*lowCap q - Dcol + Y) (hcap : L ≤ blockCap q) :
    p=q+2 ∧ Y=0 ∧ Dcol=D ∧ D=2*q-2 ∧ H=2*q*q ∧ E=2*q*q ∧ L=blockCap q := by
  have hpos : 0 < lowCap q := by unfold lowCap; linarith
  have hDle := minimal_deficit_upper q H D (hH.trans hE) hD
  have hbase : (q+2)*lowCap q - (2*q-2) = blockCap q := by ring
  have hple := mul_le_mul_of_nonneg_right hp hpos.le
  have hpw : p*lowCap q = (q+2)*lowCap q := by linarith
  have hpe : p=q+2 := mul_right_cancel₀ (ne_of_gt hpos) hpw
  have hH₀ : (q*q+2)*lowCap q - totalMass q + 2*q*q = 2*q-2 := by ring
  exact ⟨hpe, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

private theorem all_equal_of_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℚ) (u : ℚ)
    (hlo : ∀ i ∈ S, u ≤ f i) (hs : (∑ i ∈ S, f i) ≤ (S.card : ℚ)*u) :
    ∀ i ∈ S, f i = u := by
  classical
  intro i hi
  have H := Finset.sum_le_sum (s := S.erase i) (fun j hj => hlo j (mem_of_mem_erase hj))
  rw [Finset.sum_const, nsmul_eq_mul] at H
  have Hc : ((S.erase i).card : ℚ) + 1 = S.card := by
    exact_mod_cast Finset.card_erase_add_one hi
  have He := Finset.sum_erase_add (s := S) (f := f) hi
  have Hcu := congrArg (fun x : ℚ => x*u) Hc
  nlinarith only [H, Hcu, He, hs, hlo i hi]

/-- If the sum of column weights saturates the capacity sum, all columns
are tight. -/
theorem all_tight_after_saturation {ι : Type*} (S : Finset ι) (f : ι → ℚ) (cap : ℚ)
    (hhi : ∀ i ∈ S, f i ≤ cap) (hs : (S.card : ℚ)*cap ≤ ∑ i ∈ S, f i) :
    ∀ i ∈ S, f i = cap := by
  have h := all_equal_of_sum_le S (fun i => -f i) (-cap)
    (fun i hi => neg_le_neg (hhi i hi)) (by simp only [Finset.sum_neg_distrib, mul_neg]; linarith)
  intro i hi
  linarith [h i hi]

/-- If the weighted excess equals the total positive high mass, every high
has the minimum high degree. No upper bound on the number of types is used. -/
theorem all_high_minimum_after_saturation {ι : Type*}
    (S : Finset ι) (q : ℚ) (deg w : ι → ℚ)
    (hdeg : ∀ i ∈ S, q+2 ≤ deg i) (hw : ∀ i ∈ S, 0 < w i)
    (hex : ∑ i ∈ S, (deg i-(q+1))*w i = ∑ i ∈ S, w i) :
    ∀ i ∈ S, deg i = q+2 := by
  classical
  have hnn : ∀ i ∈ S, 0 ≤ (deg i-(q+2))*w i := fun i hi =>
    mul_nonneg (by linarith [hdeg i hi]) (hw i hi).le
  have heq : ∑ i ∈ S, (deg i-(q+2))*w i = 0 := by
    have hh : ∑ i ∈ S, (deg i-(q+2))*w i =
        ∑ i ∈ S, ((deg i-(q+1))*w i-w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hh, Finset.sum_sub_distrib, hex, sub_self]
  intro i hi
  have H := Finset.single_le_sum hnn hi
  rw [heq] at H
  have HH : (deg i-(q+2))*w i = 0 := le_antisymm H (hnn i hi)
  have hwne := ne_of_gt (hw i hi)
  have hz : deg i-(q+2)=0 := (mul_eq_zero.mp HH).resolve_right hwne
  linarith

/-- Two low types within the identified column weigh at least 2q, since
their summed deficit cannot exceed the column or total deficit. -/
theorem pair_mass_lower (q a b D : ℚ)
    (hD : D ≤ 2*q-2) (hab : (lowCap q-a)+(lowCap q-b) ≤ D) :
    2*q ≤ a+b := by
  unfold lowCap at hab
  linarith

/-- The arithmetic repeat-column squeeze. Each repeat has occupancy at least
two, and its repeat cost is (occupancy−1) times its mass of selected types. -/
theorem repeats_saturate {ι : Type*} (R : Finset ι) (q : ℚ)
    (p mass : ι → ℚ) (hq : 2 ≤ q)
    (hn : q-1 ≤ (R.card : ℚ))
    (hp : ∀ i ∈ R, 2 ≤ p i) (hm : ∀ i ∈ R, 2*q ≤ mass i)
    (hbudget : (∑ i ∈ R, (p i-1)*mass i) ≤ 2*q*(q-1)) :
    (R.card : ℚ) = q-1 ∧ ∀ i ∈ R, p i=2 ∧ mass i=2*q := by
  have hlo (i : ι) (hi : i ∈ R) : 2*q ≤ (p i-1)*mass i := by
    have H := mul_nonneg (show 0 ≤ p i-2 by linarith [hp i hi])
      (show 0 ≤ mass i by linarith [hm i hi])
    nlinarith only [H, hm i hi]
  have hs := Finset.sum_le_sum (s := R) hlo
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hmul := le_trans hs hbudget
  have hle : (R.card : ℚ) ≤ q-1 := by
    by_contra! h
    have H := mul_lt_mul_of_pos_right h (show 0 < 2*q by linarith)
    nlinarith only [H, hmul]
  have he := le_antisymm hle hn
  have ht := all_equal_of_sum_le R (fun i => (p i-1)*mass i) (2*q) hlo (by rw [he,mul_comm]; exact hbudget)
  refine ⟨he, fun i hi => ?_⟩
  have hx := ht i hi
  have hpos : 0 < mass i := by linarith [hm i hi]
  have hz := mul_nonneg (show 0 ≤ p i-2 by linarith [hp i hi]) hpos.le
  have hmass : mass i=2*q := by nlinarith only [hx,hz,hm i hi]
  have hp' : (p i-1)*mass i = 1*mass i := by rw [hx,hmass,one_mul]
  have hp'' := mul_right_cancel₀ (ne_of_gt hpos) hp'
  exact ⟨by linarith,hmass⟩

/-- The two selected types account for all low deficit. -/
theorem repeat_pair_consumes_deficit (q a b D : ℚ)
    (hD : D = 2*q-2) (hab : a+b = 2*q) :
    (lowCap q-a)+(lowCap q-b) = D := by
  unfold lowCap
  linarith

/-- The two repeat-row budgets force the special weights to equal q.
Upper budget inequalities suffice once the common mass is known. -/
theorem special_pair_weights (q a b : ℚ)
    (hab : a+b=2*q)
    (ha : (q-1)*b ≤ q*(lowCap q-a))
    (hb : (q-1)*a ≤ q*(lowCap q-b)) :
    a=q ∧ b=q := by
  have H1 : q*(a+b-2*q)=0 := by rw [hab,sub_self,mul_zero]
  unfold lowCap at ha hb
  constructor <;> nlinarith only [hab,ha,hb,H1]

/-- Use the minimum-low bound with the support bound. -/
theorem maximum_high_count (q m h : ℕ)
    (hm : q*q+2 ≤ m) (hs : m+h ≤ q*q+q+2) :
    h ≤ q := by omega

/-- A nonempty portion of deficit cannot survive when another portion has
already used the total budget. -/
theorem no_residual_deficit {ι : Type*} (S : Finset ι) (deficit : ι → ℚ)
    (hnn : ∀ i ∈ S, 0 ≤ deficit i) (hs : (∑ i ∈ S, deficit i) = 0) :
    ∀ i ∈ S, deficit i = 0 := by
  intro i hi
  have H := Finset.single_le_sum hnn hi
  linarith [hnn i hi]

/-- At threshold a capped low cannot have a positive repeat cost. -/
theorem capped_no_positive_repeat (q w repeatCost : ℚ)
    (hw : w = lowCap q) (hb : repeatCost ≤ q*(lowCap q-w))
    (hr : 0 ≤ repeatCost) :
    repeatCost = 0 := by
  rw [hw,sub_self,mul_zero] at hb
  linarith

/-- The arithmetic energy budget for the final high tails: at most q highs,
each at most 2q, must all have weight 2q and there must be exactly q. -/
theorem high_tails_saturate {ι : Type*} (S : Finset ι) (q : ℚ) (w : ι → ℚ)
    (hq : 0 < q) (hc : (S.card : ℚ) ≤ q)
    (hw : ∀ i ∈ S, w i ≤ 2*q) (hm : (∑ i ∈ S, w i) = 2*q*q) :
    (S.card : ℚ) = q ∧ ∀ i ∈ S, w i = 2*q := by
  have H := Finset.sum_le_sum (s := S) hw
  rw [Finset.sum_const,nsmul_eq_mul,hm] at H
  have hge : q ≤ (S.card : ℚ) := by
    by_contra! h
    have H2 := mul_lt_mul_of_pos_right h (show 0 < 2*q by linarith)
    nlinarith only [H2,H]
  have he := le_antisymm hc hge
  exact ⟨he, all_tight_after_saturation S w (2*q) hw (by rw [he,hm]; ring_nf; rfl)⟩

/-- Each exterior low has mass U, each repeat column can contain exterior
low mass at most qU; if the union covers them all, at least q−1 repeats
are required. The load/union inequality is explicit. -/
theorem repeat_count_lower (q count : ℚ) (hq : 2 ≤ q)
    (hm : (q*q-q)*lowCap q ≤ count*(q*lowCap q)) :
    q-1 ≤ count := by
  have hcap : 0 < lowCap q := by unfold lowCap; linarith
  have hpos : 0 < q*lowCap q := mul_pos (by linarith) hcap
  have heq : (q-1)*(q*lowCap q) = (q*q-q)*lowCap q := by ring
  by_contra! h
  have H := mul_lt_mul_of_pos_right h hpos
  rw [heq] at H
  linarith

#print axioms minimum_low_count
#print axioms overloaded_column_saturates
#print axioms all_tight_after_saturation
#print axioms all_high_minimum_after_saturation
#print axioms repeats_saturate
#print axioms special_pair_weights
#print axioms high_tails_saturate
#print axioms repeat_count_lower

end ReconstructionArithmetic
