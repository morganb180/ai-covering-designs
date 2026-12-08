import ActiveReduction
import ActiveSeed

open Finset BigOperators
namespace ActivePreprocess
open ActiveSeed RepeatIncidence LinearSeed
variable {X : Type} [Fintype X] [DecidableEq X]

/-- To exclude arbitrary rational over-threshold configurations it is enough
to exclude positive active ones at the same order and target capacity. -/
theorem to_config (q m : ℕ) (hm : m ≤ q^2+q+2)
    (B : Fin m → Finset X) (w : X → ℚ)
    (hp : ∀ x y, ∃ j, x∈B j ∧ y∈B j)
    (hw : ∀ x, 0≤w x)
    (hc : ∀ j, load B w j≤cap q)
    (ht : target q≤∑ i,w i) {G : Prop}
    (finish : ∀ (Y : Type) [Fintype Y] [DecidableEq Y],
      ∀ (B' : Fin m → Finset Y) (w' : Y → ℚ),
      Config q B' w' → (∑ i,w i)≤∑ i,w' i → G) : G := by
  apply Step3Active.thin_to_positive_active B hp w (cap q) hw hc
  intro Y _ _ B' hp' w' hw' hc' hmass hactive
  exact finish Y B' w'
    ⟨hw',hp',hc',ht.trans hmass,by simpa using hm,hactive⟩ hmass

end ActivePreprocess
#print axioms ActivePreprocess.to_config
