import L14
import MatchingValues

open Finset BigOperators
namespace ThreeCases

theorem exact14 : ExactValues.Exact 14 ((7:ℚ)/23) := by
  obtain ⟨⟨B,w,hB,hw,ht,hload⟩,hbound⟩ := FractionalCover14.exact_L14
  exact ⟨⟨Fin 14,inferInstance,B,w,hB,hw,ht,hload⟩,hbound⟩

/-- Attainment plus the universal lower bound in an identical model for all cases. -/
theorem exact_values :
    ExactValues.Exact 14 (7/23) ∧ ExactValues.Exact 22 (9/38) ∧ ExactValues.Exact 32 (11/57) :=
  ⟨exact14,ExactValues.exact_L22,ExactValues.exact_L32⟩

/-- Arbitrary finite supports on at most 14 labels, in unit-capacity form.
There is no rank, distinct-support or projective-plane assumption. -/
theorem unit14 {X : Type} [Fintype X] [DecidableEq X] {m : ℕ} (hm : m≤14)
    (B : Fin m → Finset X) (w : X → ℚ) (hc : ExactValues.covers B)
    (hw : ∀ i, 0≤w i) (hl : ∀ j, RepeatIncidence.load B w j≤1) :
    (∑ i,w i)≤23/7 := by
  have H := MatchingValues.bound_of_exact hm (by norm_num) exact14 B w hc hw hl
  norm_num at H ⊢
  exact H

end ThreeCases
#print axioms ThreeCases.exact_values
#print axioms ThreeCases.unit14
