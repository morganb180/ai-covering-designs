import ReconstructionPair

open Finset BigOperators
open ReconstructionPair ReconstructionIncidence ReconstructionArithmetic ReconstructionSaturation
open L14Incidences (degree covers loads)
namespace ReconstructionAnchor
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/-- Every anchor low has a strictly sharper cap if its anchor is slack. -/
theorem slack_local_cap (q : ℕ) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0≤w x) {j0 : J} {x : X} (hx : x∈B j0)
    (hd : degree B x=q+1) (hload : ∀ j, loads B w j≤blockCap (q:ℚ))
    (hN : ∑ y,w y=totalMass (q:ℚ)) :
    (q:ℚ)*w x + (blockCap (q:ℚ)-mass w (B j0)) ≤ (q:ℚ)*lowCap (q:ℚ) := by
  let C := (univ : Finset J).filter (fun j => x∈B j)
  have hj : j0∈C := by simp [C,hx]
  have HS := sum_le_sum (s:=C.erase j0) (fun j _ => hload j)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hj] at HS
  change _ ≤ ((degree B x-1 : ℕ):ℚ)*blockCap (q:ℚ) at HS
  rw [hd,Nat.add_sub_cancel] at HS
  have E := sum_erase_add (s:=C) (f:=loads B w) hj
  have E0 : loads B w j0=mass w (B j0) := rfl
  rw [E0] at E
  have R := L14Incidences.row_bound_actual B hc w hw x
  rw [hN,hd] at R
  push_cast at R
  change _ ≤ ∑ j∈C,loads B w j at R
  have I : ((q:ℚ)+1)*blockCap (q:ℚ)-totalMass (q:ℚ)=(q:ℚ)*lowCap (q:ℚ) := by ring
  linarith

/-- At threshold, a low-only block of exactly q+2 types cannot be slack.
  This removes tightness from the one-block reconstruction premise. -/
theorem crowded_anchor_tight
    (q : ℕ) (hq : 2≤q) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0≤w x) (P : Finset X) (j0 : J)
    (hP : ∀ x∈P,degree B x=q+1) (hAP : B j0⊆P) (hA : (B j0).card=q+2)
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ))
    (hPL : totalMass (q:ℚ)-2*(q:ℚ)*(q:ℚ)≤mass w P) :
    mass w (B j0)=blockCap (q:ℚ) := by
  let Q : ℚ := q
  let A := B j0
  let L := mass w A
  let R := repeatColumns B j0
  let δ := blockCap Q-L
  have hq2 : 2≤Q := by unfold Q; exact_mod_cast hq
  have d0 : 0≤δ := sub_nonneg.mpr (hload j0)
  have Upos : 0<lowCap Q := by unfold lowCap; linarith
  have Qp : 0<Q := by linarith
  have pair : ∀ j∈R, 2*Q≤mass w (A∩B j) := by
    intro j hj
    let V := A∩B j
    have hs : V⊆A := inter_subset_left
    have hp := ((mem_filter.mp hj).2).2
    rw [inter_comm] at hp
    change 2≤V.card at hp
    have hcard := card_sdiff_of_subset hs
    have hcard' : ((A \ V).card:ℚ)≤Q := by unfold Q; exact_mod_cast (show (A \ V).card≤q by
      change A.card=q+2 at hA
      omega)
    have S := sum_le_sum (s:=A \ V) (fun x hx =>
      slack_local_cap q B hc w hw (mem_sdiff.mp hx).1 (hP x (hAP (mem_sdiff.mp hx).1)) hload hN)
    change (∑ x ∈ A \ V, (Q*w x+δ)) ≤ ∑ x ∈ A \ V, Q*lowCap Q at S
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at S
    change Q*mass w (A \ V)+((A \ V).card:ℚ)*δ ≤ ((A \ V).card:ℚ)*(Q*lowCap Q) at S
    have hQS : 0≤Q*lowCap Q-δ := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by simp [A,hA])
      have SX : Q*w x+δ≤Q*lowCap Q := slack_local_cap q B hc w hw hx (hP x (hAP hx)) hload hN
      linarith [mul_nonneg Qp.le (hw x)]
    have S' := mul_le_mul_of_nonneg_right hcard' hQS
    have H := mass_split w hs
    change mass w (A \ V)+mass w V=L at H
    have I : blockCap Q-Q*lowCap Q=2*Q := by ring
    have G : Q*mass w (A \ V) ≤ Q*(Q*lowCap Q-δ) := by nlinarith only [S,S']
    have G' := le_of_mul_le_mul_left G Qp
    change 2*Q≤mass w V
    unfold δ at G'
    linarith
  let extL := P \ A
  have hcovL : mass w extL≤∑ j∈R,mass w (extL∩B j) := by
    apply exterior_mass_bound B hc j0 w hw P
    intro x hx
    rw [hP x hx,hA]; omega
  have hper : ∀ j∈R, mass w (extL∩B j)≤Q*lowCap Q := by
    intro j hj
    have hdis : Disjoint (extL∩B j) (A∩B j) := by
      rw [disjoint_left]
      intro x hx hy
      exact (mem_sdiff.mp (mem_inter.mp hx).1).2 (mem_inter.mp hy).1
    have hs : (extL∩B j)∪(A∩B j)⊆B j := by
      intro x hx
      rcases mem_union.mp hx with a|b <;> exact (mem_inter.mp ‹_›).2
    have H := mass_mono w hw hs
    unfold mass at H
    rw [sum_union hdis] at H
    change mass w (extL∩B j)+mass w (A∩B j)≤loads B w j at H
    have I : blockCap Q-2*Q=Q*lowCap Q := by ring
    linarith [pair j hj,hload j]
  have K := sum_le_sum (s:=R) hper
  rw [sum_const,nsmul_eq_mul] at K
  have H := mass_split w hAP
  change mass w extL+L=mass w P at H
  have I : totalMass Q-2*Q*Q-blockCap Q=(Q-1)*(Q*lowCap Q) := by ring
  have F : (Q-1)*(Q*lowCap Q)+δ≤(R.card:ℚ)*(Q*lowCap Q) := by
    change totalMass Q-2*Q*Q≤mass w P at hPL
    unfold δ
    linarith [hPL,H,hcovL,K,I]
  have r : Q-1≤(R.card:ℚ) := by
    apply le_of_mul_le_mul_right _ (mul_pos Qp Upos)
    linarith
  -- Strengthen the old anchor budget by the slack deficit charged in every row.
  have loc : ∀ x∈A,rowCost B w x≤Q*(lowCap Q-w x)-δ := by
    intro x hx
    let C := (univ : Finset J).filter (fun j => x∈B j)
    have hj : j0∈C := by simp [C,A] at hx ⊢; exact hx
    have HS := sum_le_sum (s:=C.erase j0) (fun j _ => hload j)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hj] at HS
    change _ ≤ ((degree B x-1 : ℕ):ℚ)*blockCap Q at HS
    rw [hP x (hAP hx),Nat.add_sub_cancel] at HS
    have E := sum_erase_add (s:=C) (f:=loads B w) hj
    change _+L=∑ j∈C,loads B w j at E
    rw [rowCost,row_repeat_identity,hN,hP x (hAP hx)]
    push_cast
    rw [add_sub_cancel_right]
    change (∑ j∈C,loads B w j)-totalMass Q-Q*w x≤Q*(lowCap Q-w x)-δ
    have I0 : (Q+1)*blockCap Q-totalMass Q=Q*lowCap Q := by ring
    unfold δ
    change _ ≤ Q*blockCap Q at HS
    linarith
  have hsub : R⊆(univ : Finset J).erase j0 := by
    intro j hj
    simp [((mem_filter.mp hj).2).1]
  have chargeU := sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => charge_nonneg B w hw A j)
  change _ ≤ ∑ j∈univ.erase j0,charge B w (B j0) j at chargeU
  rw [charge_total] at chargeU
  have HR : (∑ j∈R,charge B w A j)≤∑ x∈A, (Q*(lowCap Q-w x)-δ) := by
    apply chargeU.trans
    apply sum_le_sum
    intro x hx
    apply (sum_le_sum_of_subset_of_nonneg (s:=A.erase x) (t:=(univ : Finset X).erase x)
      (by intro y hy; simp [(mem_erase.mp hy).1])
      (fun z _ _ => term_nonneg B hc w hw x z)).trans
    exact loc x hx
  have HR0 : (∑ j∈R,charge B w A j)≤2*Q*(Q-1)-2*δ := by
    have Hexpand : ∀ x∈A, Q*(lowCap Q-w x)-δ=Q*lowCap Q-Q*w x-δ := by intro x hx; ring
    rw [sum_congr rfl Hexpand] at HR
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
      sum_const,nsmul_eq_mul] at HR
    change _ ≤ (A.card:ℚ)*(Q*lowCap Q)-Q*L-(A.card:ℚ)*δ at HR
    change A.card=q+2 at hA
    rw [hA] at HR
    push_cast at HR
    change _ ≤ (Q+2)*(Q*lowCap Q)-Q*L-(Q+2)*δ at HR
    have HE : (Q+2)*(Q*lowCap Q)-Q*L-(Q+2)*δ=2*Q*(Q-1)-2*δ := by unfold δ; ring
    simpa [HE] using HR
  have HL := sum_le_sum (s:=R) (f:=fun _ => 2*Q) (g:=charge B w A) (by
    intro j hj
    rw [charge_eq]
    have hc2 : (2:ℚ)≤((A∩B j).card:ℚ) := by
      have hh := ((mem_filter.mp hj).2).2
      rw [inter_comm] at hh
      exact_mod_cast hh
    nlinarith only [pair j hj, mul_nonneg (show 0≤((A∩B j).card:ℚ)-2 by linarith)
      (show 0≤mass w (A∩B j) by linarith [pair j hj])])
  rw [sum_const,nsmul_eq_mul] at HL
  have Hlow := mul_le_mul_of_nonneg_right r (show 0≤2*Q by linarith)
  have Dzero : δ=0 := by nlinarith only [Hlow,HL,HR0,d0]
  exact sub_eq_zero.mp Dzero |>.symm

#print axioms crowded_anchor_tight
end ReconstructionAnchor
