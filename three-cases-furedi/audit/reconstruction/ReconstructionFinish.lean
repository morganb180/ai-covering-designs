import ReconstructionCounting
import ReconstructionPlane

open Finset BigOperators
open ReconstructionPair ReconstructionAnchor ReconstructionGeometry ReconstructionIncidence
open ReconstructionArithmetic ReconstructionSaturation ReconstructionModel ReconstructionClosure ReconstructionClasses ReconstructionCounting
open L14Incidences (degree covers loads row_bound)
namespace ReconstructionFinish
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/-- Every residual class is capped and every high weight is forced. -/
theorem anchored_exact_weights (q : ℕ) (hq : 2≤q) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0<w x) (hJ : Fintype.card J=q*q+q+2)
    (hX : Fintype.card X≤q*q+q+2)
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ))
    (j0 : J) (hA : (B j0).card=q+2) (hAP : B j0⊆lows q B) :
    ∃ (a b : X) (p x : J), a≠b ∧ p≠x ∧ a∈lows q B ∧ b∈lows q B ∧
      w a=(q:ℚ) ∧ w b=(q:ℚ) ∧
      ((row B a∩row B b).card=q) ∧
      p∉row B a∩row B b ∧ x∉row B a∩row B b ∧
      row B a=insert p (row B a∩row B b) ∧ row B b=insert x (row B a∩row B b) ∧
      (∀ j,loads B w j=blockCap (q:ℚ)) ∧
      (∀ z,z∉lows q B → degree B z=q+2 ∧ p∈row B z ∧ x∈row B z ∧
        Disjoint (row B z) (row B a∩row B b) ∧ w z=2*(q:ℚ)) ∧
      (∀ z∈lows q B,z≠a → z≠b → (row B z∩(row B a∩row B b)).card=1 ∧
        p∉row B z ∧ x∉row B z ∧ w z=lowCap (q:ℚ)) ∧
      (∀ j∈(univ : Finset J) \ insert p (insert x (row B a∩row B b)),
        (((univ : Finset X) \ lows q B)∩B j).card=1) := by
  obtain ⟨_,cap,_,_⟩ := low_and_high_budgets q hq B hc w hw hJ hload hN
  obtain ⟨Mp,Mh⟩ := exact_card_from_classes q hq B hc w hw hJ hX hload hN j0 hA hAP
  obtain ⟨a,b,p,x,hab,hpx,ha,hb,wa,wb,SC,hp,hx,hpa,hxb,ht,hmH,hh,hord,hCLS⟩ :=
    anchored_class_geometry q hq B hc w hw hJ hload hN j0 hA hAP
  let S := row B a∩row B b
  let E := (univ : Finset J) \ insert p (insert x S)
  let P := lows q B
  let H := (univ : Finset X) \ P
  let O := P \ {a,b}
  let cls := ordinaryClass B a b
  have CE : E.card=q*q := exterior_card q S p x hJ SC hpx hp hx
  have hsub : ({a,b}:Finset X)⊆P := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have OC : O.card=q*q := by
    change P.card=q*q+2 at Mp
    unfold O
    rw [card_sdiff_of_subset hsub,card_insert_of_notMem (by simpa using hab),card_singleton,Mp]
    omega
  have UO : S.biUnion cls=O :=
    biUnion_ordinary_classes q B a b S (fun j hj => (hCLS j hj).1)
      (fun z hz hza hzb => (hord z hz hza hzb).1)
  have DC : (S:Set J).PairwiseDisjoint cls :=
    disjoint_ordinary_classes q B a b S (fun j hj => (hCLS j hj).1)
      (fun z hz hza hzb => (hord z hz hza hzb).1)
  have CC : ∀ j∈S,(cls j).card=q := by
    have H := card_biUnion DC
    rw [UO,OC] at H
    have H1 : (∑ _j∈S,q)=∑ j∈S,(cls j).card := by
      rw [sum_const,nsmul_eq_mul]
      change S.card=q at SC
      rw [SC,← H]
      rfl
    intro j hj
    exact ((sum_eq_sum_iff_of_le (fun j hj => (hCLS j hj).2.2)).mp H1 j hj).symm
  have CW : ∀ j∈S,∀ z∈cls j,w z=lowCap (q:ℚ) := by
    intro j hj
    have C := hCLS j hj
    exact tight_weights_of_card q w (cls j) (CC j hj) C.2.1 (fun z hz => cap z (C.1 hz))
  have OW : ∀ z∈O,w z=lowCap (q:ℚ) := by
    intro z hz
    have hx : z∈S.biUnion cls := UO.symm ▸ hz
    obtain ⟨j,hj,hzj⟩ := mem_biUnion.mp hx
    exact CW j hj z hzj
  have CAP : ∀ j∈S,∀ u∈E, (cls j∩B u).card=1 := by
    intro j hj
    have notE : j∉E := fun hu => (mem_sdiff.mp hu).2 (by simp [hj])
    apply capped_class q B hc w hw (cls j) E j notE (CC j hj) CE
    · intro z hz
      have HP := (hCLS j hj).1 hz
      have ON := (mem_sdiff.mp hz).2
      have hza : z≠a := by intro h; exact ON (by simp [h])
      have hzb : z≠b := by intro h; exact ON (by simp [h])
      obtain ⟨G,Y,Z⟩ := hord z HP hza hzb
      exact ⟨(mem_sdiff.mp hz).1,(mem_lows q B z).mp HP,CW j hj z hz,
        ordinary_tail q B ((mem_lows q B z).mp HP) G Y Z⟩
    · exact hload
    · exact hN
  have XO : ∀ j∈E, (O∩B j).card=q := by
    intro j hj
    have F : O∩B j=S.biUnion (fun u => cls u∩B j) := by
      rw [← UO]
      ext z
      simp only [mem_inter,mem_biUnion]
      constructor
      · rintro ⟨⟨u,hu,hz⟩,hjz⟩
        exact ⟨u,hu,hz,hjz⟩
      · rintro ⟨u,hu,hz,hjz⟩
        exact ⟨⟨u,hu,hz⟩,hjz⟩
    have D : (S:Set J).PairwiseDisjoint (fun u => cls u∩B j) := by
      intro u hu v hv hne
      change Disjoint (cls u∩B j) (cls v∩B j)
      exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left (DC hu hv hne))
    rw [F,card_biUnion D,sum_congr rfl (fun u hu => CAP u hu j hj),sum_const,nsmul_eq_mul,mul_one]
    exact SC
  have XH : ∀ j∈E, mass w (H∩B j)=2*(q:ℚ) := by
    intro j hj
    have hna : a∉B j := by
      intro h
      have K := (mem_row B a j).mpr h
      rw [hpa] at K
      exact (mem_sdiff.mp hj).2 (mem_insert.mpr ((mem_insert.mp K).imp id (fun hs => mem_insert.mpr (Or.inr hs))))
    have hnb : b∉B j := by
      intro h
      have K := (mem_row B b j).mpr h
      rw [hxb] at K
      exact (mem_sdiff.mp hj).2 (mem_insert.mpr (Or.inr K))
    have F : (O∩B j)∪(H∩B j)=B j := by
      ext z
      have A : z∈B j → z≠a ∧ z≠b := fun hz =>
        ⟨fun h => hna (h ▸ hz),fun h => hnb (h ▸ hz)⟩
      by_cases Z : z∈B j
      · by_cases T : z∈P
        · simp [O,H,Z,T,(A Z).1,(A Z).2]
        · simp [O,H,Z,T]
      · simp [Z]
    have OD : Disjoint (O∩B j) (H∩B j) := by
      rw [disjoint_left]
      intro z hz hy
      exact (mem_sdiff.mp (mem_inter.mp hy).1).2 (mem_sdiff.mp (mem_inter.mp hz).1).1
    have T : mass w (O∩B j)+mass w (H∩B j)=blockCap (q:ℚ) := by
      unfold mass
      rw [← sum_union OD,F]
      exact ht j
    have T0 : mass w (O∩B j)=(q:ℚ)*lowCap (q:ℚ) := by
      unfold mass
      rw [sum_congr rfl (fun z hz => OW z (mem_inter.mp hz).1),sum_const,nsmul_eq_mul,XO j hj]
    have E0 : blockCap (q:ℚ)-(q:ℚ)*lowCap (q:ℚ)=2*(q:ℚ) := by ring
    linarith
  have Hcap : ∀ z∈H,w z≤2*(q:ℚ) := by
    intro z hz
    obtain ⟨D,Pp,Xx,Ds⟩ := hh z (mem_sdiff.mp hz).2
    have C0 : (row B z∩E).card=q := high_tail q B D Ds Pp Xx hpx
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<(row B z∩E).card by rw [C0]; omega)
    have hJ0 := mem_inter.mp hj
    have H0 := Finset.single_le_sum (s:=H∩B j) (f:=w)
      (fun y _ => (hw y).le) (mem_inter.mpr ⟨hz,(mem_row B z j).mp hJ0.1⟩)
    exact H0.trans_eq (XH j hJ0.2)
  have HW : ∀ z∈H,w z=2*(q:ℚ) := by
    have Eq : (∑ z∈H,w z)=∑ _z∈H,2*(q:ℚ) := by
      rw [sum_const,nsmul_eq_mul]
      change H.card=q at Mh
      rw [Mh]
      change mass w H=_
      rw [hmH]
      ring
    exact (sum_eq_sum_iff_of_le Hcap).mp Eq
  refine ⟨a,b,p,x,hab,hpx,ha,hb,wa,wb,SC,hp,hx,hpa,hxb,ht,?_,?_,?_⟩
  · intro z hz
    obtain ⟨A,Bb,Cc,D⟩ := hh z hz
    exact ⟨A,Bb,Cc,D,HW z (mem_sdiff.mpr ⟨mem_univ _,hz⟩)⟩
  · intro z hz hza hzb
    obtain ⟨A,Bb,Cc⟩ := hord z hz hza hzb
    exact ⟨A,Bb,Cc,OW z (mem_sdiff.mpr ⟨hz,by simp [hza,hzb]⟩)⟩
  · intro j hj
    have I := XH j hj
    unfold mass at I
    rw [sum_congr rfl (fun z hz => HW z (mem_inter.mp hz).1),sum_const,nsmul_eq_mul] at I
    have pos : 0<2*(q:ℚ) := by
      have H : (2:ℚ)≤q := by exact_mod_cast hq
      linarith
    have H := (mul_left_inj' pos.ne').mp (I.trans (one_mul _).symm)
    exact_mod_cast H

#print axioms anchored_exact_weights
end ReconstructionFinish
