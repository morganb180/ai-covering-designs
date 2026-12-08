import ExactValues

open Finset BigOperators
namespace PriceControls
open RepeatIncidence ExactValues
set_option maxRecDepth 16000
set_option maxHeartbeats 0

/-- Mutating a single weight upward violates one of the prices even though
the incidence conditions are unchanged. This tests the integer capacity cap. -/
theorem corrupted_q5_capacity :
    ¬ (∀ j, load b5 (fun x => (Q5Witness.mult x:ℚ)+(if x=0 then 1 else 0)) j ≤ 55) := by
  intro h
  have hf := h 0
  have H : load b5 (fun x => (Q5Witness.mult x:ℚ)+(if x=0 then 1 else 0)) 0 = 56 := by
    decide +kernel
  rw [H] at hf
  norm_num at hf

end PriceControls
#print axioms PriceControls.corrupted_q5_capacity
