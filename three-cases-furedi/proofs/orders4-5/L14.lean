import ActiveReduction
import Incidences
import RankFree13
import TwoHigh
import Witness
import Mathlib.Tactic.FieldSimp

open Finset BigOperators
namespace FractionalCover14
open L14Incidences

/-- All branches of a reduced strict counterexample are impossible. -/
theorem reduced_impossible {X : Type} [Fintype X] [DecidableEq X]
    (B : Fin 14 → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 < w x) (h69 : ∑ x, w x = 69)
    (l : ℚ) (hl : l < 21) (hload : ∀ j, loads B w j ≤ l)
    (hcard : Fintype.card X ≤ 14)
    (ht : Fintype.card X = 14 → ∀ j, loads B w j = l) : False := by
  let P := lowSet B
  let Q := highSet B
  have hn := low_card_bounds B hc w (fun x => (hw x).le) h69 l hload hl
  have hcount : P.card + Q.card = Fintype.card X := by
    simpa [P,Q,lowSet,highSet] using
      (Finset.card_filter_add_card_filter_not (s := (univ : Finset X))
        (fun x => degree B x = 4))
  change 12 ≤ P.card at hn
  have hcases : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact exclude_no_high B hc w (fun x => (hw x).le) h69 l hload hl hcard ht
      (Finset.card_eq_zero.mp h0)
  · have H : P.card = 12 ∨ P.card = 13 := by omega
    rcases H with h12 | h13
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
      exact exclude_twelve_one B hc w (fun x => (hw x).le) h69 l hload hl h12 a ha
    · have h14 : Fintype.card X = 14 := by omega
      exact L14RankFree13.exclude_13_1_rank_free B w l hc (fun x => (hw x).le) h69
        (ht h14) hl h13 h1
  · have h12 : P.card = 12 := by omega
    have h14 : Fintype.card X = 14 := by omega
    obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h2
    exact L14TwoHigh.exclude_twelve_two B hc w (fun x => (hw x).le) h69 l hload hl
      h12 a b hab he (ht h14)

/-- Universal lower bound for arbitrary finite rationally weighted pair covers. -/
theorem universal_lower {X : Type} [Fintype X] [DecidableEq X]
    (B : Fin 14 → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) :
    ∃ j, (7:ℚ)/23 ≤ loads B w j := by
  by_contra h
  push Not at h
  exact Step3Active.reduce_normalized_14 B hc w hw h1 h
    (fun Y _ _ C hC u hu h69 cap hc21 hCu hcard ht =>
      reduced_impossible C hC u hu h69 cap hc21 hCu hcard ht)

/-- Upper bound in the same Finset interface as the lower bound. -/
theorem upper_attained :
    ∃ (B : Fin 14 → Finset (Fin 14)) (w : Fin 14 → ℚ),
      covers B ∧ (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧
        ∀ j, loads B w j = (7:ℚ)/23 := by
  let B : Fin 14 → Finset (Fin 14) := fun j => univ.filter (fun i => Step3Witness.incident i j)
  refine ⟨B,Step3Witness.rationalWeight,?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨j,hx,hy⟩ := Step3Witness.witness_covers x y
    exact ⟨j,by simp [B,hx],by simp [B,hy]⟩
  · intro x
    exact (Step3Witness.witness_rational_normalized.1 x).le
  · decide +kernel
  · decide +kernel

/-- The weighted optimum equals 7/23: attained, and no finite pair
cover has every block strictly below it. -/
theorem exact_L14 :
    (∃ (B : Fin 14 → Finset (Fin 14)) (w : Fin 14 → ℚ),
      covers B ∧ (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧
        ∀ j, loads B w j = (7:ℚ)/23) ∧
    (∀ (X : Type) [Fintype X] [DecidableEq X]
      (B : Fin 14 → Finset X) (w : X → ℚ),
      covers B → (∀ x, 0 ≤ w x) → (∑ x, w x = 1) →
        ∃ j, (7:ℚ)/23 ≤ loads B w j) :=
  ⟨upper_attained, fun _ _ _ B w hc hw h1 => universal_lower B hc w hw h1⟩

/-- The same universal lower bound for ordinary equal-weight covering designs,
as an integer inequality with no rounding assumptions. -/
theorem integer_lower {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (B : Fin 14 → Finset X) (hc : covers B) :
    ∃ j, 7 * Fintype.card X ≤ 23 * (B j).card := by
  let v : ℚ := Fintype.card X
  have v0 : 0 < v := by
    unfold v
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have hsum : ∑ _ : X, (1:ℚ)/v = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    change v * (1/v) = 1
    field_simp
  obtain ⟨j,hj⟩ := universal_lower B hc (fun _ => 1/v)
    (fun _ => div_nonneg (by norm_num) v0.le) hsum
  unfold loads at hj
  rw [Finset.sum_const,nsmul_eq_mul, ← mul_div_assoc, mul_one] at hj
  have H := (le_div_iff₀ v0).mp hj
  have H' : (7:ℚ)*v ≤ 23*((B j).card : ℚ) := by linarith
  unfold v at H'
  exact ⟨j,by exact_mod_cast H'⟩

/-- Replicate each type according to its integer multiplicity. -/
def witnessPoints := Sigma fun i : Fin 14 => Fin (Step3Witness.mult i)
instance : Fintype witnessPoints := inferInstanceAs (Fintype (Sigma fun i : Fin 14 => Fin (Step3Witness.mult i)))
instance : DecidableEq witnessPoints := inferInstanceAs (DecidableEq (Sigma fun i : Fin 14 => Fin (Step3Witness.mult i)))

def expandedBlocks (j : Fin 14) : Finset witnessPoints :=
  univ.filter (fun x => Step3Witness.incident x.1 j)

theorem integer_upper : Fintype.card witnessPoints = 69 ∧
    covers expandedBlocks ∧ ∀ j, (expandedBlocks j).card = 21 := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · intro x y
    obtain ⟨j,hx,hy⟩ := Step3Witness.witness_covers x.1 y.1
    exact ⟨j,by simp [expandedBlocks,hx],by simp [expandedBlocks,hy]⟩
  · decide +kernel

#print axioms integer_lower
#print axioms integer_upper

#print axioms reduced_impossible
#print axioms universal_lower
#print axioms upper_attained
#print axioms exact_L14

end FractionalCover14
