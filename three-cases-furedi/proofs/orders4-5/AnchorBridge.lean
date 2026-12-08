import ActiveOrders
import ReconstructionCounting

open Finset BigOperators
namespace AnchorBridge
open ActiveSeed LinearSeed SeedBridge RepeatIncidence
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/-- Combines the v008 exact-anchor theorem with arbitrary matching mass at or
above the threshold, using positive rescaling to the theorem's normalization. -/
theorem anchor_min_lows (q : ℕ) (hq : 3≤q)
    (B : J → Finset X) (w : X → ℚ) (C : Config q B w)
    (hJ : Fintype.card J = q*q+q+2)
    (j : J) (ha : (B j).card=q+2) (hsub : B j ⊆ low B q) :
    (low B q).card=q*q+2 := by
  have hr : (3:ℚ)≤q := by exact_mod_cast hq
  have ht : 0<target q := by dsimp [target,cap]; positivity
  have hs : 0 < ∑ i,w i := ht.trans_le C.mass
  let k := target q/(∑ i,w i)
  have hk0 : 0<k := div_pos ht hs
  have hk1 : k≤1 := (div_le_iff₀ hs).2 (by simpa using C.mass)
  let z : X → ℚ := fun i => k*w i
  have hpos : ∀ i,0<z i := fun i => mul_pos hk0 (C.positives i)
  have hcap : ∀ j, L14Incidences.loads B z j ≤ ReconstructionArithmetic.blockCap (q:ℚ) := by
    intro ℓ
    unfold L14Incidences.loads z
    rw [←mul_sum]
    have h0 : 0 ≤ ∑ i ∈ B ℓ,w i := sum_nonneg (fun i _ => (C.positives i).le)
    exact (mul_le_of_le_one_left h0 hk1).trans (C.capacity ℓ)
  have hZ : (∑ i,z i)=ReconstructionArithmetic.totalMass (q:ℚ) := by
    unfold z
    rw [←mul_sum]
    dsimp [k]
    rw [div_mul_cancel₀ _ (ne_of_gt hs)]
    dsimp [target,cap]
    ring
  have hX : Fintype.card X≤q*q+q+2 := C.active.trans (by
    have hl : (tight B q w).card≤Fintype.card J := by
      simpa [tight] using card_le_card (filter_subset (fun j => load B w j=cap q) (univ:Finset J))
    exact hl.trans hJ.le)
  have hm := ReconstructionCounting.exact_card_from_classes q (by omega) B
    C.pairs z hpos hJ hX hcap hZ j ha hsub
  exact hm.1

theorem low_only_large (q : ℕ) (hq : 3≤q) (B : J→Finset X) (w : X→ℚ)
    (C : Config q B w) (hJ : Fintype.card J=q*q+q+2)
    (hM : q*q+2 < (low B q).card) (j : J) (hT : j∈tight B q w)
    (hP : B j⊆low B q) :
    q+3 ≤ (B j).card := by
  have hqR : (3:ℚ)≤q := by exact_mod_cast hq
  have hc : ∀ i ∈ B j, w i≤lowUnit q := fun i hi =>
    low_cap B (low B q) q hq w (fun i => (C.positives i).le) C.pairs
      (fun _ h => (mem_filter.mp h).2) C.capacity C.mass i (hP hi)
  have hu := sum_le_sum (s:=B j) hc
  rw [sum_const,nsmul_eq_mul] at hu
  have hj : load B w j=cap q := (mem_filter.mp hT).2
  change load B w j≤_ at hu
  rw [hj] at hu
  have hlow : q+2 ≤ (B j).card := by
    by_contra! hn
    have hh : ((B j).card:ℚ)≤(q:ℚ)+1 := by exact_mod_cast (show (B j).card≤q+1 by omega)
    have hpos : 0≤lowUnit q := by dsimp [lowUnit]; linarith
    have h := mul_le_mul_of_nonneg_right hh hpos
    have h' : ((q:ℚ)+1)*lowUnit q=cap q-1 := by dsimp [lowUnit,cap]; ring
    linarith only [h,h',hu]
  by_contra! hn
  have he : (B j).card=q+2 := by omega
  have h := anchor_min_lows q hq B w C hJ j he hP
  omega

/-- Full active 22-label structural bridge; geometric completion and the
unrestricted LP support reduction are separate from this theorem. -/
theorem order4_linear_seed (B : J→Finset X) (w : X→ℚ)
    (C : Config 4 B w) (hJ : Fintype.card J=22) :
    ∃ L ⊆ low B 4, 16 ≤ L.card ∧ linear B L := by
  apply ActiveOrders.q4_seed C
  intro hM j hj hsub
  exact low_only_large 4 (by decide) B w C hJ hM j hj hsub

end AnchorBridge
#print axioms AnchorBridge.anchor_min_lows
#print axioms AnchorBridge.low_only_large
#print axioms AnchorBridge.order4_linear_seed
