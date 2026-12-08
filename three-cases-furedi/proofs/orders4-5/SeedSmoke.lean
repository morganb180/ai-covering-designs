import AnchorBridge
import Q4Witness

open Finset BigOperators
namespace SeedSmoke
open ActiveSeed RepeatIncidence LinearSeed
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def cols (j : Fin 22) : Finset (Fin 22) := univ.filter (fun x => Q4Witness.incident x j)
def weights (i : Fin 22) : ℚ := (Q4Witness.mult i : ℚ)

theorem witness_config : Config 4 cols weights := by
  refine ⟨?_,?_,?_,?_,by decide,?_⟩
  · intro i
    unfold weights
    exact_mod_cast Q4Witness.witness_mult_pos i
  · intro x y
    obtain ⟨j,hx,hy⟩ := Q4Witness.witness_covers x y
    exact ⟨j,by simp [cols,hx],by simp [cols,hy]⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness_produces_seed :
    ∃ L ⊆ low cols 4, 16≤L.card ∧ SeedBridge.linear cols L :=
  AnchorBridge.order4_linear_seed cols weights witness_config (by decide)

/-- Removing label zero destroys an actual pair relation in this witness. -/
def broken (j : Fin 22) : Finset (Fin 22) := if j=0 then ∅ else cols j

theorem corrupted_not_a_cover : ¬ ∀ x y, ∃ j, x ∈ broken j ∧ y ∈ broken j := by
  decide +kernel

end SeedSmoke
#print axioms SeedSmoke.witness_produces_seed
#print axioms SeedSmoke.corrupted_not_a_cover
