import ReconstructionIncidence
import ReconstructionArithmetic

open Finset BigOperators
open ReconstructionIncidence ReconstructionArithmetic
open L14Incidences (degree covers loads)
namespace ReconstructionSaturation
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem mass_mono (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) {P Q : Finset X} (h : P⊆Q) :
    mass w P ≤ mass w Q := Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

theorem mass_split (w : X → ℚ) {P Q : Finset X} (h : P⊆Q) :
    mass w (Q \ P)+mass w P = mass w Q := Finset.sum_sdiff h

/-- On a tight low-only block of q+2 types, two selected incident types
carry at least 2q, with no hypothesis on the total low-type count. -/
theorem anchored_pair_mass (q : ℕ) (hq : 2 ≤ q)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (A S : Finset X)
    (hA : A.card=q+2) (hm : mass w A=blockCap (q:ℚ))
    (hcap : ∀ x∈A, w x ≤ lowCap (q:ℚ)) (hSA : S⊆A) (hS : 2 ≤ S.card) :
    2*(q:ℚ) ≤ mass w S := by
  have HC := Finset.card_sdiff_of_subset hSA
  have ha : (A \ S).card ≤ q := by rw [hA] at HC; omega
  have H := Finset.sum_le_sum (s := A \ S) (fun x hx => hcap x (Finset.mem_sdiff.mp hx).1)
  rw [Finset.sum_const,nsmul_eq_mul] at H
  have HCQ : ((A \ S).card:ℚ) ≤ (q:ℚ) := by exact_mod_cast ha
  have two : (2:ℚ) ≤ (q:ℚ) := by exact_mod_cast hq
  have HL := mul_le_mul_of_nonneg_right HCQ (show 0 ≤ lowCap (q:ℚ) by
    unfold lowCap; linarith)
  have HM := mass_split w hSA
  change mass w (A \ S) ≤ _ at H
  rw [hm] at HM
  have Hq : blockCap (q:ℚ) - (q:ℚ)*lowCap (q:ℚ) = 2*(q:ℚ) := by ring
  linarith

/-- The actual incidence hypotheses force an extremal number of repeat
columns and an exact mass partition. This is the first geometric stage;
identifying the special pair and recovering plane axioms are separate. -/
theorem anchored_geometry_saturation
    (q : ℕ) (hq : 2 ≤ q) (B : J → Finset X) (hcov : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (P : Finset X) (j0 : J)
    (hP : ∀ x∈P, degree B x=q+1) (hSA : B j0 ⊆ P)
    (hA : (B j0).card=q+2) (hm : mass w (B j0) = blockCap (q:ℚ))
    (hcap : ∀ x∈P, w x ≤ lowCap (q:ℚ))
    (hload : ∀ j, loads B w j ≤ blockCap (q:ℚ))
    (hN : ∑ x,w x=totalMass (q:ℚ))
    (hPL : totalMass (q:ℚ)-2*(q:ℚ)*(q:ℚ) ≤ mass w P) :
    ((repeatColumns B j0).card:ℚ) = (q:ℚ)-1 ∧
    (∀ j∈repeatColumns B j0, (B j0 ∩ B j).card=2 ∧
      mass w (B j0 ∩ B j)=2*(q:ℚ)) ∧
    mass w P = totalMass (q:ℚ)-2*(q:ℚ)*(q:ℚ) := by
  classical
  let Q : ℚ := q
  let R := repeatColumns B j0
  let A := B j0
  let extL := P \ A
  have two : 2 ≤ Q := by unfold Q; exact_mod_cast hq
  have hUV : 0 < Q*lowCap Q := by
    unfold lowCap
    exact mul_pos (by linarith) (by linarith)
  have hs : mass w extL + mass w A = mass w P := mass_split w hSA
  have hB : Q*(Q-1)*lowCap Q ≤ mass w extL := by
    have H : totalMass Q - 2*Q*Q - blockCap Q = Q*(Q-1)*lowCap Q := by ring
    change mass w A=blockCap Q at hm
    linarith
  have hS : mass w extL ≤ ∑ j ∈ R,mass w (extL∩B j) := by
    apply exterior_mass_bound B hcov j0 w hw P
    intro x hx
    rw [hP x hx,hA]
    omega
  have hp : ∀ j∈R, 2 ≤ ((A ∩ B j).card:ℚ) := by
    intro j hj
    have H := (Finset.mem_filter.mp hj).2.2
    rw [Finset.inter_comm] at H
    exact_mod_cast H
  have hpair : ∀ j∈R, 2*Q ≤ mass w (A∩B j) := by
    intro j hj
    have H : 2 ≤ (A∩B j).card := by exact_mod_cast hp j hj
    exact anchored_pair_mass q hq w hw A (A∩B j) hA hm
      (fun x hx => hcap x (hSA hx)) Finset.inter_subset_left H
  have hu : ∀ j∈R, mass w (extL∩B j) ≤ Q*lowCap Q := by
    intro j hj
    have hdis : Disjoint (extL∩B j) (A∩B j) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 (Finset.mem_inter.mp hy).1
    have hsub : (extL∩B j)∪(A∩B j) ⊆ B j := by
      intro x hx
      rcases Finset.mem_union.mp hx with a|b <;> exact (Finset.mem_inter.mp ‹_›).2
    have HM := mass_mono w hw hsub
    unfold mass at HM
    rw [Finset.sum_union hdis] at HM
    change mass w (extL∩B j)+mass w (A∩B j) ≤ loads B w j at HM
    have he : blockCap Q-2*Q=Q*lowCap Q := by ring
    linarith [hpair j hj,hload j]
  have hS2 := Finset.sum_le_sum (s:=R) hu
  rw [Finset.sum_const,nsmul_eq_mul] at hS2
  have hR : Q-1 ≤ (R.card:ℚ) := by
    apply repeat_count_lower Q (R.card:ℚ) two
    nlinarith only [hB,hS,hS2]
  have hcharge := anchored_repeat_budget B hcov w hw j0 (q+1) (blockCap Q)
    (totalMass Q) (fun x hx => hP x (hSA hx)) hload hN
  simp_rw [charge_eq] at hcharge
  rw [hA,hm] at hcharge
  have id : ((q+2:ℕ):ℚ)*(((q+1:ℕ):ℚ)*blockCap Q-totalMass Q)-
      (((q+1:ℕ):ℚ)-1)*blockCap Q=2*Q*(Q-1) := by
    norm_num
    unfold Q
    ring
  rw [id] at hcharge
  obtain ⟨HC,HS⟩ := repeats_saturate R Q (fun j => ((A ∩ B j).card:ℚ))
    (fun j => mass w (A∩B j)) two hR hp hpair hcharge
  refine ⟨HC,fun j hj => ⟨by exact_mod_cast (HS j hj).1,(HS j hj).2⟩,?_⟩
  rw [HC] at hS2
  have HQ : totalMass Q - 2*Q*Q - blockCap Q = (Q-1)*(Q*lowCap Q) := by ring
  change _ = totalMass Q-2*Q*Q
  linarith

/-- The same accounting forbids a tight low-only block of exactly q+2
types strictly below threshold, without assuming the minimal low count. -/
theorem strict_anchor_impossible
    (q : ℕ) (hq : 2 ≤ q) (B : J → Finset X) (hcov : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (P : Finset X) (j0 : J) (L : ℚ)
    (hP : ∀ x∈P, degree B x=q+1) (hSA : B j0 ⊆ P)
    (hA : (B j0).card=q+2) (hm : mass w (B j0) = L)
    (hcap : ∀ x∈P, w x ≤ lowCap (q:ℚ))
    (hload : ∀ j, loads B w j ≤ L)
    (hN : ∑ x,w x=totalMass (q:ℚ))
    (hPL : totalMass (q:ℚ)-2*(q:ℚ)*(q:ℚ) ≤ mass w P)
    (hstrict : L < blockCap (q:ℚ)) (hpos : (q:ℚ)*lowCap (q:ℚ) < L) :
    False := by
  classical
  let Q : ℚ := q
  let R := repeatColumns B j0
  let A := B j0
  let extL := P \ A
  have two : 2 ≤ Q := by unfold Q; exact_mod_cast hq
  have hs : mass w extL + mass w A = mass w P := mass_split w hSA
  have hB : Q*(Q-1)*lowCap Q ≤ mass w extL := by
    have H : totalMass Q - 2*Q*Q - blockCap Q = Q*(Q-1)*lowCap Q := by ring
    change mass w A=L at hm
    linarith
  have hS : mass w extL ≤ ∑ j ∈ R,mass w (extL∩B j) := by
    apply exterior_mass_bound B hcov j0 w hw P
    intro x hx
    rw [hP x hx,hA]
    omega
  have hp : ∀ j∈R, 2 ≤ ((A ∩ B j).card:ℚ) := by
    intro j hj
    have H := (Finset.mem_filter.mp hj).2.2
    rw [Finset.inter_comm] at H
    exact_mod_cast H
  have hpair : ∀ j∈R, L-Q*lowCap Q ≤ mass w (A∩B j) := by
    intro j hj
    let V := A∩B j
    have hVA : V⊆A := Finset.inter_subset_left
    have h2 : 2 ≤ V.card := by exact_mod_cast hp j hj
    have HC := Finset.card_sdiff_of_subset hVA
    change A.card = q+2 at hA
    have ha : (A \ V).card ≤ q := by rw [hA] at HC; omega
    have HE := Finset.sum_le_sum (s := A \ V)
      (fun x hx => hcap x (hSA (Finset.mem_sdiff.mp hx).1))
    rw [Finset.sum_const,nsmul_eq_mul] at HE
    have HCQ : ((A \ V).card:ℚ) ≤ Q := by unfold Q; exact_mod_cast ha
    have HH := mul_le_mul_of_nonneg_right HCQ (show 0 ≤ lowCap Q by unfold lowCap; linarith)
    have HM := mass_split w hVA
    change mass w (A \ V) ≤ _ at HE
    change mass w A=L at hm
    rw [hm] at HM
    linarith
  have hu : ∀ j∈R, mass w (extL∩B j) ≤ Q*lowCap Q := by
    intro j hj
    have hdis : Disjoint (extL∩B j) (A∩B j) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 (Finset.mem_inter.mp hy).1
    have hsub : (extL∩B j)∪(A∩B j) ⊆ B j := by
      intro x hx
      rcases Finset.mem_union.mp hx with a|b <;> exact (Finset.mem_inter.mp ‹_›).2
    have HM := mass_mono w hw hsub
    unfold mass at HM
    rw [Finset.sum_union hdis] at HM
    change mass w (extL∩B j)+mass w (A∩B j) ≤ loads B w j at HM
    linarith [hpair j hj,hload j]
  have hS2 := Finset.sum_le_sum (s:=R) hu
  rw [Finset.sum_const,nsmul_eq_mul] at hS2
  have hR : Q-1 ≤ (R.card:ℚ) := by
    apply repeat_count_lower Q (R.card:ℚ) two
    nlinarith only [hB,hS,hS2]
  have hcharge := anchored_repeat_budget B hcov w hw j0 (q+1) L
    (totalMass Q) (fun x hx => hP x (hSA hx)) hload hN
  simp_rw [charge_eq] at hcharge
  rw [hA,hm] at hcharge
  have hmincharge (j : J) (hj : j∈R) :
      L-Q*lowCap Q ≤ (((A∩B j).card:ℚ)-1)*mass w (A∩B j) := by
    have HH := mul_nonneg (show 0 ≤ ((A∩B j).card:ℚ)-2 by linarith [hp j hj])
      (show 0 ≤ mass w (A∩B j) by
        have hpp := hpair j hj
        change Q*lowCap Q < L at hpos
        linarith)
    nlinarith only [HH,hpair j hj]
  have HH := Finset.sum_le_sum (s:=R) hmincharge
  rw [Finset.sum_const,nsmul_eq_mul] at HH
  have H1 := mul_le_mul_of_nonneg_right hR (show 0 ≤ L-Q*lowCap Q by
    change Q*lowCap Q < L at hpos
    linarith)
  have he : (Q+2)*((Q+1)*L-totalMass Q)-Q*L-(Q-1)*(L-Q*lowCap Q)
        = (Q*Q+Q+3)*(L-blockCap Q) := by ring
  have hUpper : (∑ j ∈ R, (((A ∩ B j).card:ℚ)-1)*mass w (A∩B j)) ≤
      (Q+2)*((Q+1)*L-totalMass Q)-Q*L := by
    norm_num [Q] at hcharge ⊢
    simpa [R,A] using hcharge
  have HH' : (Q-1)*(L-Q*lowCap Q) ≤ (Q+2)*((Q+1)*L-totalMass Q)-Q*L :=
    H1.trans (HH.trans hUpper)
  have Hbad := mul_neg_of_pos_of_neg (show 0 < Q*Q+Q+3 by nlinarith)
    (show L-blockCap Q<0 by exact sub_neg.mpr hstrict)
  linarith only [HH',he,Hbad]

#print axioms strict_anchor_impossible
#print axioms anchored_pair_mass
#print axioms anchored_geometry_saturation
end ReconstructionSaturation
