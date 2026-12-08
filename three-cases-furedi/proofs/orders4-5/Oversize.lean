import ActiveOrders

open Finset BigOperators
namespace Oversize
open RepeatIncidence LinearSeed ActiveSeed
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem budget_surcharge {q : ℕ} {B : J → Finset X} {w : X → ℚ}
    (hq : 3≤q) (C : Config q B w) :
    (∑ i ∈ mins B q,w i)+(∑ i ∈ overs B q,w i)+
     (∑ i ∈ overs B q, (((row B i).card:ℚ)-((q:ℚ)+2))*w i) ≤ 2*(q:ℚ)^2 := by
  let P := low B q
  let G := mins B q
  let O := overs B q
  obtain ⟨hpart,_,hdis⟩ := part_sets hq C
  change (univ:Finset X)=P∪(G∪O) at hpart
  change Disjoint G O at hdis
  have ht : ∀ i, ((q:ℚ)+1)*w i +
      (if i∈G then w i else 0) + (if i∈O then w i else 0) +
      (if i∈O then (((row B i).card:ℚ)-((q:ℚ)+2))*w i else 0) =
      ((row B i).card:ℚ)*w i := by
    intro i
    by_cases hg : i∈G
    · have ho : i∉O := Finset.disjoint_left.mp hdis hg
      have hs : (row B i).card=q+2 := (mem_filter.mp hg).2
      simp only [hg,ho,ite_true,ite_false,hs,Nat.cast_add,Nat.cast_ofNat]
      ring
    · by_cases ho : i∈O
      · simp only [hg,ho,ite_true,ite_false]
        ring
      · have hi : i∈P := by
          have h : i∈(univ:Finset X) := mem_univ i
          simpa only [hpart,mem_union,hg,ho,or_false] using h
        have hs : (row B i).card=q+1 := (mem_filter.mp hi).2
        simp [hg,ho,hs]
  have hs := sum_congr (s₁:=(univ:Finset X)) rfl (fun i _ => ht i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,
    sum_ite_mem,sum_ite_mem,sum_ite_mem,univ_inter,univ_inter,
    ←SeedBudget.load_sum] at hs
  have hloads := sum_le_sum (s:=(univ:Finset J)) (fun j _ => C.capacity j)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hloads
  have hc : (Fintype.card J:ℚ) ≤ ((q:ℚ)^2+q+2) := by exact_mod_cast C.labels
  have hcap : 0 ≤ cap q := by dsimp [cap]; positivity
  have hh := hloads.trans (mul_le_mul_of_nonneg_right hc hcap)
  have hm := mul_le_mul_of_nonneg_left C.mass (show 0≤(q:ℚ)+1 by positivity)
  have hE : ((q:ℚ)^2+q+2)*cap q-((q:ℚ)+1)*target q=2*(q:ℚ)^2 := by
    dsimp [target,cap]; ring
  change (∑ i ∈ G,w i)+(∑ i ∈ O,w i)+_ ≤ _
  linarith only [hs,hh,hm,hE]

/-- A single low-only label with r lows demands at least r U minus its
load, even before counting incidence deficits on other columns. -/
theorem one_low_budget {q : ℕ} (r : ℕ) {B : J → Finset X} {w : X → ℚ}
    (hq : 3≤q) (C : Config q B w)
    (j : J) (hs : B j ⊆ low B q) (hr : r ≤ (B j).card) :
    (r:ℚ)*lowUnit q-cap q ≤ ∑ i ∈ low B q,(lowUnit q-w i) := by
  have hD : ∀ i∈low B q,0≤lowUnit q-w i := fun i hi => sub_nonneg.mpr
    (low_cap B (low B q) q hq w (fun i => (C.positives i).le)
      C.pairs (fun _ hz => (mem_filter.mp hz).2) C.capacity C.mass i hi)
  have h := sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hD i hi)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have hqR : (3:ℚ)≤q := by exact_mod_cast hq
  have hU : 0≤lowUnit q := by dsimp [lowUnit]; linarith
  have hr' : (r:ℚ)≤(B j).card := by exact_mod_cast hr
  have hh := mul_le_mul_of_nonneg_right hr' hU
  have hm := C.capacity j
  unfold load at hm
  linarith only [h,hh,hm]

end Oversize
#print axioms Oversize.budget_surcharge
#print axioms Oversize.one_low_budget
