import ReconstructionSaturation

open Finset BigOperators
open ReconstructionIncidence ReconstructionArithmetic ReconstructionSaturation
open L14Incidences (degree covers loads)
namespace ReconstructionPair
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def rowCost (B : J → Finset X) (w : X → ℚ) (x : X) : ℚ :=
  ∑ y ∈ univ.erase x, ((common B x y : ℚ)-1)*w y

theorem term_nonneg (B : J → Finset X) (hc : covers B) (w : X → ℚ)
    (hw : ∀ x, 0 ≤ w x) (x y : X) : 0 ≤ ((common B x y : ℚ)-1)*w y := by
  have H : (1:ℚ) ≤ (common B x y:ℚ) := by exact_mod_cast common_pos B hc x y
  exact mul_nonneg (sub_nonneg.mpr H) (hw y)

theorem term_le_row (B : J → Finset X) (hc : covers B) (w : X → ℚ)
    (hw : ∀ x, 0 ≤ w x) {x y : X} (h : y ≠ x) :
    ((common B x y : ℚ)-1)*w y ≤ rowCost B w x :=
  Finset.single_le_sum (fun z _ => term_nonneg B hc w hw x z) (by simp [h])

theorem common_symm (B : J → Finset X) (x y : X) : common B x y = common B y x := by
  simp [common,and_comm]

theorem common_two (B : J → Finset X) {x y : X} {j k : J} (hk : k ≠ j)
    (hxj : x ∈ B j) (hyj : y ∈ B j) (hxk : x ∈ B k) (hyk : y ∈ B k) :
    2 ≤ common B x y := by
  have H : {k,j} ⊆ (univ : Finset J).filter (fun l => x∈B l ∧ y∈B l) := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl <;> simp [hxj,hyj,hxk,hyk]
  simpa [common,hk] using card_le_card H

theorem low_row_cost (q : ℕ) (B : J → Finset X) (w : X → ℚ) (x : X)
    (hd : degree B x=q+1) (hload : ∀ j,loads B w j ≤ blockCap (q:ℚ))
    (hN : ∑ y,w y=totalMass (q:ℚ)) :
    rowCost B w x ≤ (q:ℚ)*(lowCap (q:ℚ)-w x) := by
  have H := Finset.sum_le_sum (s := univ.filter (fun j => x∈B j))
      (fun j _ => hload j)
  rw [sum_const,nsmul_eq_mul] at H
  change _ ≤ (degree B x:ℚ)*blockCap (q:ℚ) at H
  rw [hd] at H
  rw [rowCost,row_repeat_identity,hN,hd]
  push_cast at H ⊢
  have I : ((q:ℚ)+1)*blockCap (q:ℚ)-totalMass (q:ℚ)=(q:ℚ)*lowCap (q:ℚ) := by ring
  linarith

theorem no_repeat_of_capped (q : ℕ) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0<w x) {x y : X} (hxy : y≠x)
    (hd : degree B x=q+1) (hcapped : w x=lowCap (q:ℚ))
    (hload : ∀ j,loads B w j ≤ blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ)) :
    common B x y=1 := by
  have r := low_row_cost q B w x hd hload hN
  rw [hcapped,sub_self,mul_zero] at r
  have h := (term_le_row B hc w (fun z => (hw z).le) hxy).trans r
  have hp := common_pos B hc x y
  by_contra hne
  have htwo : (2:ℚ) ≤ (common B x y:ℚ) := by exact_mod_cast (show 2 ≤ common B x y by omega)
  nlinarith only [h, mul_nonneg (show 0≤(common B x y:ℚ)-2 by linarith) (hw y).le, hw y]

/-- At every saturated repeat, its two anchor members exhaust the deficit;
  every anchor type outside that pair is capped. -/
theorem capped_outside_pair (q : ℕ) (w : X → ℚ) (A P : Finset X)
    (hs : P⊆A) (ha : A.card=q+2) (hp : P.card=2)
    (hA : mass w A=blockCap (q:ℚ)) (hP : mass w P=2*(q:ℚ))
    (hcap : ∀ x∈A,w x ≤ lowCap (q:ℚ)) {x : X} (hx : x∈A \ P) :
    w x=lowCap (q:ℚ) := by
  have H := mass_split w hs
  rw [hA,hP] at H
  have card : (A \ P).card=q := by
    have := Finset.card_sdiff_of_subset hs
    omega
  have Hsum : (∑ z ∈ A \ P, (lowCap (q:ℚ)-w z))=0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card]
    change (q:ℚ)*lowCap (q:ℚ)-mass w (A \ P)=0
    have I : blockCap (q:ℚ)-2*(q:ℚ)=(q:ℚ)*lowCap (q:ℚ) := by ring
    linarith
  have Hx := Finset.single_le_sum (f:=fun z => lowCap (q:ℚ)-w z)
    (fun z hz => sub_nonneg.mpr (hcap z (mem_sdiff.mp hz).1)) hx
  linarith [hcap x (mem_sdiff.mp hx).1]

/-- All repeat columns meet exactly the same two anchor types. -/
theorem unique_repeating_pair (q : ℕ) (hq : 2≤q) (B : J → Finset X)
    (hc : covers B) (w : X → ℚ) (hw : ∀ x,0<w x) (j0 : J)
    (hdeg : ∀ x∈B j0,degree B x=q+1) (hA : (B j0).card=q+2)
    (hM : mass w (B j0)=blockCap (q:ℚ))
    (hcap : ∀ x∈B j0,w x≤lowCap (q:ℚ))
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ))
    (hr : ((repeatColumns B j0).card:ℚ)=(q:ℚ)-1)
    (hSat : ∀ j∈repeatColumns B j0, (B j0∩B j).card=2 ∧ mass w (B j0∩B j)=2*(q:ℚ)) :
    ∃ a b : X, a≠b ∧ a∈B j0 ∧ b∈B j0 ∧ w a+w b=2*(q:ℚ) ∧
        (∀ j∈repeatColumns B j0, B j0∩B j={a,b}) ∧
        (∀ x∈B j0 \ {a,b}, w x=lowCap (q:ℚ)) := by
  have two : (2:ℚ)≤(q:ℚ) := by exact_mod_cast hq
  have pos : 0<(repeatColumns B j0).card := by
    have h : (0:ℚ)<((repeatColumns B j0).card:ℚ) := by linarith
    exact_mod_cast h
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨a,b,hab,hEq⟩ := card_eq_two.mp (hSat j hj).1
  have ha : a∈B j0 := (mem_inter.mp (show a∈B j0∩B j by simp [hEq])).1
  have hb : b∈B j0 := (mem_inter.mp (show b∈B j0∩B j by simp [hEq])).1
  have hOut : ∀ x∈B j0 \ {a,b}, w x=lowCap (q:ℚ) := by
    intro x hx
    apply capped_outside_pair q w (B j0) (B j0∩B j) inter_subset_left hA
      (hSat j hj).1 hM (hSat j hj).2 hcap
    exact hEq.symm ▸ hx
  refine ⟨a,b,hab,ha,hb,?_,?_,hOut⟩
  · have hh := (hSat j hj).2
    simpa [hEq,mass,hab] using hh
  intro k hk
  apply eq_of_subset_of_card_le
  · intro x hx
    by_contra hxout
    have hxx := mem_inter.mp hx
    have hcx := hOut x (mem_sdiff.mpr ⟨hxx.1,hxout⟩)
    obtain ⟨c,d,hcd,hdEq⟩ := card_eq_two.mp (hSat k hk).1
    have hy : ∃ y∈B j0∩B k, y≠x := by
      by_cases hh : c=x
      · exact ⟨d,by simp [hdEq],by simpa [hh] using hcd.symm⟩
      · exact ⟨c,by simp [hdEq],hh⟩
    obtain ⟨y,hy,hyx⟩ := hy
    have hyy := mem_inter.mp hy
    have hk0 := ((mem_filter.mp hk).2).1
    have HC := common_two B hk0 hxx.1 hyy.1 hxx.2 hyy.2
    have h1 := no_repeat_of_capped q B hc w hw hyx (hdeg x hxx.1) hcx hload hN
    omega
  · rw [(hSat k hk).1]; simp [hab]

theorem common_exact (q : ℕ) (B : J → Finset X) (j0 : J) {a b : X} (hab : a≠b)
    (ha : a∈B j0) (hb : b∈B j0)
    (hr : ((repeatColumns B j0).card:ℚ)=(q:ℚ)-1)
    (hpair : ∀ j∈repeatColumns B j0, B j0∩B j={a,b}) :
    common B a b=q := by
  have r : (repeatColumns B j0).card+1=q := by
    have H : ((repeatColumns B j0).card:ℚ)+1=(q:ℚ) := by linarith
    exact_mod_cast H
  have hnot : j0∉repeatColumns B j0 := by simp [repeatColumns]
  have HS : (univ : Finset J).filter (fun j => a∈B j ∧ b∈B j)
      = insert j0 (repeatColumns B j0) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    constructor
    · intro h
      by_cases hj : j=j0
      · exact Or.inl hj
      · right
        have hsub : {a,b} ⊆ B j∩B j0 := by
          intro z hz
          simp only [mem_insert,mem_singleton] at hz
          rcases hz with rfl|rfl <;> simp [h.1,h.2,ha,hb]
        have hcard := card_le_card hsub
        simp [hab] at hcard
        simp [repeatColumns,hj,hcard]
    · rintro (rfl|hj)
      · exact ⟨ha,hb⟩
      · have hia : a∈B j0∩B j := by simp [hpair j hj]
        have hib : b∈B j0∩B j := by simp [hpair j hj]
        exact ⟨(mem_inter.mp hia).2,(mem_inter.mp hib).2⟩
  rw [common,HS,card_insert_of_notMem hnot,r]

theorem saturated_pair_weights (q : ℕ) (_hq : 2≤q) (B : J → Finset X)
    (hc : covers B) (w : X → ℚ) (hw : ∀ x,0<w x) {a b : X}
    (hab : a≠b) (hca : common B a b=q)
    (hda : degree B a=q+1) (hdb : degree B b=q+1)
    (hMass : w a + w b=2*(q:ℚ))
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ)) :
    w a=(q:ℚ) ∧ w b=(q:ℚ) := by
  have h1 := (term_le_row B hc w (fun z => (hw z).le) hab.symm).trans
    (low_row_cost q B w a hda hload hN)
  have h2 := (term_le_row B hc w (fun z => (hw z).le) hab).trans
    (low_row_cost q B w b hdb hload hN)
  rw [common_symm B b a,hca] at h2
  rw [hca] at h1
  unfold lowCap at h1 h2
  have E1 : (q:ℚ)*w a+((q:ℚ)-1)*w b=(2*(q:ℚ)*(q:ℚ)-2*(q:ℚ))+w a := by
    nlinarith only [congrArg (fun y : ℚ => ((q:ℚ)-1)*y) hMass]
  have E2 : (q:ℚ)*w b+((q:ℚ)-1)*w a=(2*(q:ℚ)*(q:ℚ)-2*(q:ℚ))+w b := by
    nlinarith only [congrArg (fun y : ℚ => ((q:ℚ)-1)*y) hMass]
  constructor <;> linarith

theorem no_third_repeat (q : ℕ) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0<w x) {a b z : X}
    (hab : a≠b) (hza : z≠a) (hzb : z≠b) (hca : common B a b=q)
    (hda : degree B a=q+1) (ha : w a=(q:ℚ)) (hb : w b=(q:ℚ))
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ)) :
    common B a z=1 := by
  let f : X → ℚ := fun y => ((common B a y:ℚ)-1)*w y
  have hsub : {b,z} ⊆ (univ : Finset X).erase a := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [hab.symm,hza]
  have H := sum_le_sum_of_subset_of_nonneg (f:=f) hsub
    (fun y _ _ => term_nonneg B hc w (fun i => (hw i).le) a y)
  rw [sum_insert (by simpa using hzb.symm),sum_singleton] at H
  change _ ≤ rowCost B w a at H
  have h0 := low_row_cost q B w a hda hload hN
  rw [ha] at h0
  have hzero : f z ≤ 0 := by
    unfold f at H
    rw [hb,hca] at H
    unfold lowCap at h0
    nlinarith only [H,h0]
  have hp := common_pos B hc a z
  by_contra hne
  have ht : (2:ℚ)≤(common B a z:ℚ) := by exact_mod_cast (show 2≤common B a z by omega)
  unfold f at hzero
  nlinarith only [hzero, hw z, mul_nonneg (show 0≤(common B a z:ℚ)-2 by linarith) (hw z).le]

#print axioms unique_repeating_pair
#print axioms common_exact
#print axioms saturated_pair_weights
#print axioms no_third_repeat
end ReconstructionPair
