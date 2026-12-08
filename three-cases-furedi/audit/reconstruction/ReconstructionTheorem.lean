import ReconstructionFinish

open Finset BigOperators
open ReconstructionPair ReconstructionAnchor ReconstructionGeometry ReconstructionIncidence
open ReconstructionArithmetic ReconstructionSaturation ReconstructionModel ReconstructionClosure ReconstructionClasses ReconstructionCounting ReconstructionFinish
open L14Incidences (degree covers loads)
namespace ReconstructionTheorem
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def projected (B : J → Finset X) (b : X) (x : J) (z : {y : X // y≠b}) :
    Finset {j : J // j≠x} := (row B z.val).subtype (fun j => j≠x)

theorem card_projected (B : J → Finset X) (b : X) (x : J) (z : {y : X // y≠b}) :
    (projected B b x z).card=((row B z.val).erase x).card := by
  unfold projected
  rw [card_subtype]
  congr 1
  ext j
  simp [and_comm]

theorem projected_inter (B : J → Finset X) (b : X) (x : J) (u v : {z : X // z≠b}) :
    (projected B b x u∩projected B b x v).card
      =((row B u.val∩row B v.val).erase x).card := by
  have H : projected B b x u∩projected B b x v=
      (row B u.val∩row B v.val).subtype (fun j => j≠x) := by
    ext j
    simp [projected]
  rw [H,card_subtype]
  congr 1
  ext j
  simp [and_comm]

theorem card_remove_one {Y : Type} [Fintype Y] [DecidableEq Y] (y : Y) :
    Fintype.card {z : Y // z≠y}=Fintype.card Y-1 := by
  rw [Fintype.card_subtype_compl (fun z : Y => z=y),Fintype.card_subtype_eq]

theorem exterior_unique_intersection (B : J → Finset X) (P : Finset X)
    {p x : J} {S : Finset J} {u v : X} (huv : u≠v)
    (hu : u∉P) (hv : v∉P)
    (hp : p∈row B u ∧ p∈row B v) (hpx : p≠x)
    (hS : Disjoint (row B u) S)
    (H : ∀ j∈(univ : Finset J) \ insert p (insert x S),(((univ : Finset X) \ P)∩B j).card=1) :
    ((row B u∩row B v).erase x).card=1 := by
  have h0 : (row B u∩row B v).erase x={p} := by
    ext j
    simp only [mem_erase,mem_inter,mem_singleton]
    constructor
    · intro ⟨hjx,hju,hjv⟩
      by_contra hjp
      have hjS : j∉S := fun hs => (disjoint_left.mp hS) hju hs
      have hjE : j∈(univ : Finset J) \ insert p (insert x S) := by simp [hjp,hjx,hjS]
      have HS : ({u,v}:Finset X)⊆((univ : Finset X) \ P)∩B j := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        have huj := (mem_row B u j).mp hju
        have hvj := (mem_row B v j).mp hjv
        rcases hz with rfl|rfl <;> simp [hu,hv,huj,hvj]
      have K := card_le_card HS
      rw [H j hjE] at K
      simpa [huv] using K
    · rintro rfl
      exact ⟨hpx,hp.1,hp.2⟩
  rw [h0,card_singleton]

/-- End-to-end anchored reconstruction. The plane is formed on actual labels
and actual support types by deleting x and b. Its defining line at p is the
retained special a; precisely the other lines through p were enlarged. -/
theorem reconstruct_plane (q : ℕ) (hq : 2≤q) (B : J → Finset X) (hc : covers B)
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
      (∀ z,z∉lows q B → degree B z=q+2 ∧ p∈row B z ∧ x∈row B z ∧ w z=2*(q:ℚ)) ∧
      (∀ z∈lows q B,z≠a → z≠b → p∉row B z ∧ x∉row B z ∧ w z=lowCap (q:ℚ)) ∧
      ∃ plane : @Configuration.ProjectivePlane {j : J // j≠x} {z : X // z≠b}
          (ReconstructionPlane.incidence (projected B b x)),
        @Configuration.ProjectivePlane.order _ _ (ReconstructionPlane.incidence (projected B b x)) plane=q := by
  obtain ⟨a,b,p,x,hab,hpx,ha,hb,wa,wb,SC,hp,hx,hpa,hxb,ht,hh,ho,hE⟩ :=
    anchored_exact_weights q hq B hc w hw hJ hX hload hN j0 hA hAP
  obtain ⟨PL,HH⟩ := exact_card_from_classes q hq B hc w hw hJ hX hload hN j0 hA hAP
  have F : Fintype.card X=q*q+q+2 := by
    have T := card_sdiff_of_subset (subset_univ (lows q B))
    rw [card_univ,PL,HH] at T
    omega
  have XL : Fintype.card {z : X // z≠b}=q*q+q+1 := by rw [card_remove_one,F]; omega
  have JP : Fintype.card {j : J // j≠x}=q*q+q+1 := by rw [card_remove_one,hJ]; omega
  have xa : x∉row B a := by rw [hpa]; simp [hpx.symm,hx]
  have pa : p∈row B a := by rw [hpa]; simp
  have sz : ∀ z,(projected B b x z).card=q+1 := by
    intro z
    rw [card_projected]
    by_cases hz : z.val∈lows q B
    · have hnot : x∉row B z.val := by
        by_cases he : z.val=a
        · simpa [he] using xa
        · exact (ho z.val hz he z.property).2.2.1
      rw [erase_eq_of_notMem hnot]
      exact (mem_lows q B z.val).mp hz
    · obtain ⟨dd,pp,xx,_,_⟩ := hh z.val hz
      rw [card_erase_of_mem xx]
      change degree B z.val-1=q+1
      rw [dd]; omega
  have L : ∀ u v : {z : X // z≠b},u≠v →
        ((row B u.val∩row B v.val).erase x).card=1 := by
    have ord : ∀ u v : X, u≠v → u∈lows q B → u≠a → u≠b →
        ((row B u∩row B v).erase x).card=1 := by
      intro u v huv hu hua hub
      have H := ho u hu hua hub
      have C := no_repeat_of_capped q B hc w hw huv.symm
        ((mem_lows q B u).mp hu) H.2.2.2 hload hN
      rw [erase_eq_of_notMem (fun hx => H.2.2.1 (mem_inter.mp hx).1),← common_as_inter,C]
    have special_high : ∀ v : X,v∉lows q B →
        ((row B a∩row B v).erase x).card=1 := by
      intro v hv
      have V := hh v hv
      have G : row B a∩row B v={p} := by
        ext j
        constructor
        · intro H
          have HA := (mem_inter.mp H).1
          rw [hpa] at HA
          rcases mem_insert.mp HA with he|hs
          · simp [he]
          · exact False.elim ((disjoint_left.mp V.2.2.2.1) (mem_inter.mp H).2 hs)
        · intro H
          have he : j=p := mem_singleton.mp H
          subst j
          exact mem_inter.mpr ⟨pa,V.2.1⟩
      rw [G,erase_eq_of_notMem (by simp [hpx.symm]),card_singleton]
    intro u v huv
    have ne : u.val≠v.val := fun h => huv (Subtype.ext h)
    by_cases hu : u.val∈lows q B
    · by_cases hua : u.val=a
      · by_cases hv : v.val∈lows q B
        · rw [inter_comm]
          exact ord v.val u.val ne.symm hv (fun h => ne (hua.trans h.symm)) v.property
        · rw [hua]
          exact special_high v.val hv
      · exact ord u.val v.val ne hu hua u.property
    · by_cases hv : v.val∈lows q B
      · rw [inter_comm]
        by_cases hva : v.val=a
        · rw [hva]
          exact special_high u.val hu
        · exact ord v.val u.val ne.symm hv hva v.property
      · exact exterior_unique_intersection B (lows q B) ne hu hv
          ⟨(hh u.val hu).2.1,(hh v.val hv).2.1⟩ hpx (hh u.val hu).2.2.2.1 hE
  have hi : ∀ u v : {z : X // z≠b},u≠v →
        (projected B b x u∩projected B b x v).card=1 := by
    intro u v he
    rw [projected_inter,L u v he]
  exact ⟨a,b,p,x,hab,hpx,ha,hb,wa,wb,SC,hp,hx,hpa,hxb,ht,
    fun z hz => ⟨(hh z hz).1,(hh z hz).2.1,(hh z hz).2.2.1,(hh z hz).2.2.2.2⟩,
    fun z hz hza hzb => (ho z hz hza hzb).2,
    ReconstructionPlane.recoveredPlane (projected B b x) q hq XL JP sz hi,
    ReconstructionPlane.recovered_order (projected B b x) q hq XL JP sz hi⟩

#print axioms reconstruct_plane
end ReconstructionTheorem
